#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
sprint/C/scan2p.py -- 2p 族纵向链 + 因子网格扫描，判定最紧 (S).

口径（与 129 点基线一致，已逐点复现）：
  * 论文口径 g_chi = (L'/L)(1/2+s, chi mod N)，含非本原 Euler 因子；
    用「模 N 直接 Hurwitz」表示  L(u,chi) = N^{-u} Σ_{a∈(Z/N)*} chi(a) ζ(u, a/N)，
    再对 (Z/N)* ≅ (Z/m)* (m=N/2 奇) 的循环群直积做多维 ifft 求全部奇特征。
  * E_N = P_N - D_N - K_N；D_N/K_N/P_N(w) 采用 s/c/fastcore.py 的「修正」实现
    （logPN_A、p=2 局部项只扣一次；r/n 的重复扣除会给出不同的 ||T||）。
  * 离散化 M_ij = dt·E_N(s_i, conj z_j)/((1+s_i)(1+conj z_j))，s∈{α+it}∪{β+it}，
    α=1/log N, β=1/8, T=10, dt=0.1 (n=402)；||T_N|| = max|eig M| (M 已 Hermitian 化)。
  * δ_N = sqrt(𝔖(N)/N)·(log N)^{3/2}, c_N = ||T_N||/δ_N.

对大 p：char_table(p) 会产生 ((p-1)/2, p-1) 的稠密矩阵（N=10^6 时 ~2TB，不可行）。
本脚本用「离散对数重排 + ifft」精确复现 CHI@Z（验证到 1e-12），并把 Hurwitz ζ
的 log(av+n) 预算，按 u 逐点流式计算，不构造 (nch × npts) 稠密 g 矩阵。

用法：
  ./scan2p.py validate              # 与 fastcore/ncore 交叉验证（小 N）
  ./scan2p.py scan                  # 主链 + 因子网格，逐点追加写 scan2p.csv
  ./scan2p.py fit                   # 读 scan2p.csv，回归拟合，写 fit.json
  ./scan2p.py one N1,N2,...         # 只算给定 N（调试）
"""
import os, sys, math, json, time, csv, argparse, resource
import numpy as np
from scipy.special import gamma as GAM

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
for _d in (ROOT, os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n")):
    if _d not in sys.path:
        sys.path.insert(0, _d)
import ll_core as LC

T, DT, BETA = 10.0, 0.1, 0.125
NN, KK = 64, 20                      # 与 ll_core.hurwitz 相同
_BK = [float(LC._B[2 * k]) / math.factorial(2 * k) for k in range(1, KK + 1)]
LOG2 = math.log(2.0)
E10 = math.exp(10.0)                # 论文适用域 N > e^10 ≈ 22026.47
CSV_PATH = os.path.join(HERE, "scan2p.csv")
FIT_PATH = os.path.join(HERE, "fit.json")

# ---------------------------------------------------------------------------
# 小工具
# ---------------------------------------------------------------------------
def peak_mb():
    import platform
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # macOS: bytes; Linux: KB
    return r / (1024.0 * 1024.0) if platform.system() == "Darwin" else r / 1024.0

def prime_factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out

def factor_powers(n):
    """返回 [(q, e)]：n = ∏ q^e（q 为素数，e>=1）。"""
    n = int(n)
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out

def odd_primes_of(m):
    return [q for (q, e) in factor_powers(m)]

def next_prime_near(x, primes_sieve):
    """返回最接近 x 的素数（primes_sieve = 递增 numpy 素数数组）。"""
    i = int(np.searchsorted(primes_sieve, x))
    cands = []
    for j in (i - 1, i, i + 1):
        if 0 <= j < len(primes_sieve):
            cands.append(int(primes_sieve[j]))
    return min(cands, key=lambda p: abs(p - x))

# ---------------------------------------------------------------------------
# Hurwitz ζ(u, a) 与 ∂_u ζ(u, a)：与 ll_core.hurwitz / ncore.hurwitz_z_zd 同一
# Euler–Maclaurin 展开 (Nn=64, K=20)，但预算 LOG[n]=log(a+n)，按 u 逐点流式。
# ---------------------------------------------------------------------------
def make_hz(shifts, nn=None):
    """预算与 shifts 数组绑定的静态量。shifts = a/N ∈ (0,1)，长度 = φ(N)。"""
    nn = NN if nn is None else int(nn)
    if nn < 2:
        raise ValueError("Hurwitz prefix must be at least 2")
    a = np.ascontiguousarray(shifts, dtype=np.float64)
    LOG = np.log(a[None, :] + np.arange(nn, dtype=np.float64)[:, None])   # (nn, M)
    W = a + nn
    LW = np.log(W)
    Wk = np.empty((KK, len(a)), dtype=np.float64)
    # W^{-(2k-1)}，用递推避免多次幂
    wi = 1.0 / W
    w2 = wi * wi
    cur = wi.copy()
    for k in range(1, KK + 1):
        Wk[k - 1] = cur
        cur = cur * w2
    return LOG, W, LW, Wk

def zeta_zd(u, LOG, W, LW, Wk, chunk=8):
    """返回 ζ(u,a), ∂_u ζ(u,a)（长度 M 的 complex128 数组）。"""
    M = W.shape[0]
    Z = np.zeros(M, dtype=np.complex128)
    Zd = np.zeros(M, dtype=np.complex128)
    prefix = LOG.shape[0]
    for n0 in range(0, prefix, chunk):
        L = LOG[n0:n0 + chunk]
        E = np.exp(-u * L)                       # (chunk, M)
        Z += E.sum(axis=0)
        Zd -= (E * L).sum(axis=0)
    EW = np.exp(-u * LW)
    um1 = u - 1.0
    P = W / um1 + 0.5
    Pp = -W / (um1 * um1)
    pf = u                                       # (u)_{2k-1}
    sd = 1.0 / u                                 # d/du log (u)_{2k-1}
    for k in range(1, KK + 1):
        if k > 1:
            pf = pf * (u + 2 * k - 3) * (u + 2 * k - 2)
            sd = sd + 1.0 / (u + 2 * k - 3) + 1.0 / (u + 2 * k - 2)
        Q = (_BK[k - 1] * pf) * Wk[k - 1]
        P += Q
        Pp += (_BK[k - 1] * pf * sd) * Wk[k - 1]
    Z += EW * P
    Zd += EW * (Pp - LW * P)
    return Z, Zd

# ---------------------------------------------------------------------------
# 模 N 全体奇特征：群直积分解 + 多维 ifft
# ---------------------------------------------------------------------------
def primitive_root_power(q, e):
    """(Z/q^e)^* 的一个生成元，q 为奇素数，e>=1。"""
    qe = q ** e
    d = q ** (e - 1) * (q - 1)
    g0 = int(LC.primitive_root(q))
    rs = prime_factors(d)

    def is_gen(cand):
        if cand % q == 0:
            return False
        return pow(cand, d, qe) == 1 and all(pow(cand, d // r, qe) != 1 for r in rs)

    # e=1: 只需检查 g0；e>=2: g0 + t*q (t=0..q-1) 覆盖所有 ≡g0 (mod q) 的提升
    for t in range(1 if e == 1 else q):
        cand = (g0 + t * q) % qe
        if is_gen(cand):
            return cand
    raise RuntimeError("no primitive root mod %d^%d" % (q, e))

def char_data(N):
    """返回 (dims, shift_flat, odd_mask, phiN)。
    shift_flat[e] = a_e/N，a_e 为 (Z/N)^* 中的奇剩余；
    chi_k(a_e) = exp(2πi Σ k_i e_i/d_i)；odd_mask 选出 χ(-1)=-1 的 k。
    """
    assert N % 2 == 0
    m = N // 2
    assert m % 2 == 1
    qe_list = factor_powers(m)
    dims, gens = [], []
    for (q, e) in qe_list:
        qe = q ** e
        d = q ** (e - 1) * (q - 1)
        g = primitive_root_power(q, e)
        Mi = m // qe
        inv = pow(Mi, -1, qe)
        G = (1 + (g - 1) * Mi * inv) % m        # CRT: G≡g (mod qe), G≡1 (mod 其它)
        dims.append(d)
        gens.append((G, d))
    # U[e] = ∏ G_i^{e_i} mod m，形状 dims
    U = np.ones((1,), dtype=np.int64)
    for (G, d) in gens:
        pw = np.empty(d, dtype=np.int64)
        x = 1
        for t in range(d):
            pw[t] = x
            x = x * G % m
        U = (U[..., None] * pw[None, :]) % m
    U = U.reshape(tuple(dims))
    # 奇提升：U 偶则取 U+m（m 奇 ⇒ U+m 奇）
    aodd = np.where(U % 2 == 1, U, U + m)
    shift = aodd.astype(np.float64) / float(N)
    shift_flat = np.ascontiguousarray(shift.ravel())
    Ksum = np.zeros(dims, dtype=np.int64)
    for i, d in enumerate(dims):
        shp = [1] * len(dims)
        shp[i] = d
        Ksum = Ksum + np.arange(d, dtype=np.int64).reshape(shp)
    odd_mask = (Ksum % 2 == 1).ravel()
    phiN = int(np.prod(dims))
    return dims, shift_flat, odd_mask, phiN

def _tail(u, W, LW, Wk):
    """Euler–Maclaurin 尾部 P(u,a), P'(u,a)（长度 M 数组）。"""
    um1 = u - 1.0
    pf = u
    sd = 1.0 / u
    ck = np.empty(KK, dtype=np.complex128)
    ckp = np.empty(KK, dtype=np.complex128)
    for k in range(1, KK + 1):
        if k > 1:
            pf = pf * (u + 2 * k - 3) * (u + 2 * k - 2)
            sd = sd + 1.0 / (u + 2 * k - 3) + 1.0 / (u + 2 * k - 2)
        ck[k - 1] = _BK[k - 1] * pf
        ckp[k - 1] = _BK[k - 1] * pf * sd
    P = W / um1 + 0.5 + ck @ Wk
    Pp = -W / (um1 * um1) + ckp @ Wk
    return P, Pp

def _dft_odd_ratio(Z, Zd, dims, odd_mask, phase=None):
    """返回 (Mul_d/Mul) 在奇特征上的值；1-D 情形用剪枝 ifft (只算奇频 bin)。"""
    if len(dims) == 1:
        M = dims[0]
        assert M % 2 == 0
        L = M // 2
        tw = np.exp(2j * np.pi * np.arange(L) / M) if phase is None else phase
        g = (Z[:L] - Z[L:]) * tw
        gd = (Zd[:L] - Zd[L:]) * tw
        F = np.fft.ifft(g)
        Fd = np.fft.ifft(gd)
        return Fd / F
    else:
        F = np.fft.ifftn(Z.reshape(dims))
        Fd = np.fft.ifftn(Zd.reshape(dims))
        return (Fd.ravel() / F.ravel())[odd_mask]

def g_matrix(N, s_arr, charinfo=None, verbose=False, direct=False, nn=None):
    """(ns, nch) 全部奇特征的论文口径 g_chi(s_i)。

    s_arr 顺序固定为 [α+i·ts, β+i·ts]；对 t 网格用复乘递推
    exp(-u LOG) = exp(-(1/2+σ)LOG)·exp(-i ts[0] LOG)·(exp(-i Δt LOG))^j，
    避免每个 (u,n) 都做一次复指数（这是 N=10^6 可行性的关键）。
    direct=True 走朴素路径（仅用于交叉验证）。
    """
    t0 = time.time()
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    dims, shift_flat, odd_mask, phiN = charinfo or char_data(N)
    prefix = NN if nn is None else int(nn)
    LOG, W, LW, Wk = make_hz(shift_flat, nn=prefix)
    ns = len(s_arr)
    nt = ns // 2
    ts = s_arr[:nt].imag.copy()
    nch = int(odd_mask.sum())
    g = np.empty((ns, nch), dtype=np.complex128)
    lN = math.log(float(N))
    phase = None
    if len(dims) == 1:
        L = dims[0] // 2
        phase = np.exp(2j * np.pi * np.arange(L) / dims[0])

    if direct:
        for i, s in enumerate(s_arr):
            u = 0.5 + s
            Z, Zd = zeta_zd(u, LOG, W, LW, Wk)
            gg = _dft_odd_ratio(Z, Zd, dims, odd_mask, phase)
            g[i, :] = gg - lN
        if verbose:
            print("    g_matrix(direct): %d pts %.1fs" % (ns, time.time() - t0), flush=True)
        return g, phiN

    for si in range(2):
        sigma = s_arr[si * nt].real
        a_real = 0.5 + sigma
        dt = ts[1] - ts[0]
        Q = np.exp(-1j * dt * LOG)                    # (NN,M) complex, |Q|=1
        CUR = (np.exp(-a_real * LOG) * np.exp(-1j * ts[0] * LOG)).astype(np.complex128)
        for j in range(nt):
            u = a_real + 1j * ts[j]
            Z = np.zeros(W.shape[0], dtype=np.complex128)
            Zd = np.zeros(W.shape[0], dtype=np.complex128)
            for n0 in range(0, prefix, 16):
                C = CUR[n0:n0 + 16]
                Lg = LOG[n0:n0 + 16]
                Z += C.sum(axis=0)
                Zd -= (C * Lg).sum(axis=0)
            EW = np.exp(-u * LW)
            P, Pp = _tail(u, W, LW, Wk)
            Z += EW * P
            Zd += EW * (Pp - LW * P)
            g[si * nt + j, :] = _dft_odd_ratio(Z, Zd, dims, odd_mask, phase) - lN
            CUR *= Q
        del CUR, Q
    if verbose:
        print("    g_matrix: N=%d phi=%d nch=%d ns=%d  %.1fs" %
              (N, phiN, nch, ns, time.time() - t0), flush=True)
    return g, phiN

# ---------------------------------------------------------------------------
# D_N, P_N(w)（Euler 乘积）, ζ(w)：逐字照搬 s/c/fastcore.py 的「修正」实现
# （p=2 局部项只扣一次；logPN_A 的素数乘积 + E1 尾项）
# ---------------------------------------------------------------------------
def zeta_derivs(u, Nn=64, K=20):
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    n = np.arange(Nn, dtype=np.float64)
    lb = np.log(1.0 + n)
    E = np.exp(-u[:, None] * lb[None, :])
    S0 = E.sum(axis=1); S1 = -(E * lb[None, :]).sum(axis=1)
    S2 = (E * lb[None, :] ** 2).sum(axis=1)
    w_ = float(Nn) + 1.0; lw = math.log(w_)
    W = np.exp(-u * lw); um1 = u - 1.0
    T0 = w_ / um1 * W; dT0 = -T0 * lw - T0 / um1
    d2T0 = W * (w_ * lw ** 2 / um1 + 2 * w_ * lw / um1 ** 2 + 2 * w_ / um1 ** 3)
    T1 = 0.5 * W; dT1 = -0.5 * lw * W; d2T1 = 0.5 * lw ** 2 * W
    Z = S0 + T0 + T1; Z1 = S1 + dT0 + dT1; Z2 = S2 + d2T0 + d2T1
    P = np.empty((len(u), K), np.complex128)
    Sd = np.empty((len(u), K), np.complex128)
    Sdd = np.empty((len(u), K), np.complex128)
    P[:, 0] = u; Sd[:, 0] = 1.0 / u; Sdd[:, 0] = -1.0 / u ** 2
    for k in range(2, K + 1):
        P[:, k - 1] = P[:, k - 2] * (u + (2 * k - 3)) * (u + (2 * k - 2))
        Sd[:, k - 1] = Sd[:, k - 2] + 1.0 / (u + (2 * k - 3)) + 1.0 / (u + (2 * k - 2))
        Sdd[:, k - 1] = Sdd[:, k - 2] - 1.0 / (u + (2 * k - 3)) ** 2 - 1.0 / (u + (2 * k - 2)) ** 2
    for k in range(1, K + 1):
        m2 = 2 * k - 1
        Q = _BK[k - 1] * P[:, k - 1] * np.exp(-(u + m2) * lw)
        aa = Sd[:, k - 1] - lw; bb = Sdd[:, k - 1]
        Z += Q; Z1 += Q * aa; Z2 += Q * (aa * aa + bb)
    return Z, Z1, Z2

def zeta_val(u):
    return zeta_derivs(np.atleast_1d(np.asarray(u, dtype=np.complex128)))[0]

def _Psi_vec(s_arr):
    Z, Z1, Z2 = zeta_derivs(np.atleast_1d(np.asarray(s_arr, dtype=np.complex128)))
    r = Z1 / Z
    return Z2 / Z - r * r

def _D_N_grid_fast(w_arr):
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w_arr)
    for m in range(1, len(LC.C_COEFF) + 1):
        c = LC.C_COEFF[m - 1]
        if c == 0:
            continue
        out += c * _Psi_vec(m * (1.0 + w_arr))
    return out - LC._rm_small_primes(w_arr, None)   # None → 只扣 p=2

_PCACHE = {}
def _lPN_all(w):
    key = w.tobytes()
    if key in _PCACHE:
        return _PCACHE[key]
    p = LC._PR_XP_o.astype(float); X = float(LC._XP)
    tot = np.zeros(len(w), dtype=np.complex128); step = 512
    for i0 in range(0, len(w), step):
        wc = w[i0:i0 + step]; acc = np.zeros(len(wc), dtype=np.complex128)
        for j0 in range(0, len(p), 1024):
            pp = p[j0:j0 + 1024]
            acc += np.log1p(pp[None, :] ** (-wc[:, None]) / (pp[None, :] - 2.0)).sum(axis=1)
        tot[i0:i0 + step] = acc
    def tail(wc, V=40.0, npts=1200):
        v = np.linspace(0.0, V, npts)[None, :]
        f = np.exp(-wc[:, None] * v) / (math.log(X) + v)
        return X ** (-wc) * np.trapezoid(f, v, axis=1)
    val = tot + tail(w) - 0.5 * tail(2 * w)
    _PCACHE[key] = val
    return val

def pieces_fast(uw, N):
    Zv = zeta_val(uw)
    lPN = _lPN_all(uw).copy()
    D = _D_N_grid_fast(uw)
    for q in odd_primes_of(N):
        if int(q) == 2:
            continue
        qf = float(q)
        r = qf ** (-(1.0 + uw))
        D -= math.log(qf) ** 2 * r / (1.0 - r)
        lPN -= np.log1p(qf ** (-uw) / (qf - 2.0))
    return D, np.exp(lPN), Zv

# ---------------------------------------------------------------------------
# 组装离散算子
# ---------------------------------------------------------------------------
def build_M(N, alpha=None, beta=BETA, T=T, dt=DT, charinfo=None, verbose=False):
    if alpha is None:
        alpha = 1.0 / math.log(N)
    t0 = time.time(); tg = tp = 0.0
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts]); n = len(s)
    SN = LC.S_ser(N)
    g, phiN = g_matrix(N, s, charinfo=charinfo, verbose=verbose)
    tg = time.time() - t0
    P = (2.0 / phiN) * (g @ g.conj().T)
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    t1 = time.time()
    Dv, PNv, Zv = pieces_fast(uw, N)
    tp = time.time() - t1
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    D = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
    M = 0.5 * (M + M.conj().T)
    ev = np.linalg.eigvalsh(M)
    norm = float(np.abs(ev).max())
    mu_max = float(np.abs(ev).max())
    # log μ_max vs log N 的局部斜率稍后在拟合阶段用相邻点做；此处存全部特征值备用
    return dict(N=N, alpha=alpha, SN=SN, phi2=phiN / 2.0, norm=norm,
                delta=math.sqrt(SN / N) * math.log(N) ** 1.5, herm=herm,
                n=n, nch=g.shape[1], secs=time.time() - t0, t_g=tg, t_pieces=tp,
                ev_top=float(np.sort(np.abs(ev))[::-1][0]))

# ---------------------------------------------------------------------------
# 逐点记录
# ---------------------------------------------------------------------------
FIELDS = ["tag", "family", "N", "S", "phi2", "alpha", "normT", "delta", "c",
          "eta", "Theta", "rho", "herm", "nch", "secs", "peak_mb", "domain",
          "slope_mumax", "logN", "loglogN", "log_mumax"]

def delta_N(N):
    return math.sqrt(LC.S_ser(N) / N) * math.log(N) ** 1.5

def eta_theta(N, SN, h=None):
    if h is None:
        h = math.log(max(math.log(N), math.e))     # h(N) = loglog N
    eta = h * h * math.log(N) ** 3 / (N * SN)
    eta = min(eta, 0.25)
    Theta = 1.0 / (2.0 * math.sqrt(eta * (1.0 - eta)))
    return eta, Theta

def measure(N, family, tag, charinfo=None, verbose=False):
    t0 = time.time()
    r = build_M(N, charinfo=charinfo, verbose=verbose)
    c = r["norm"] / r["delta"]
    eta, Theta = eta_theta(N, r["SN"])
    rec = dict(tag=tag, family=family, N=int(N), S=r["SN"], phi2=r["phi2"],
               alpha=r["alpha"], normT=r["norm"], delta=r["delta"], c=c,
               eta=eta, Theta=Theta, rho=c / Theta, herm=r["herm"],
               nch=r["nch"], secs=round(time.time() - t0, 2), peak_mb=round(peak_mb(), 1),
               domain=("论文域" if N > E10 else "外推/模拟"),
               slope_mumax="", logN=math.log(N), loglogN=math.log(math.log(N)),
               log_mumax=math.log(r["norm"]))
    return rec

# ---------------------------------------------------------------------------
# validate
# ---------------------------------------------------------------------------
def do_validate():
    import fastcore as FC
    import ncore as NC
    import ncore_fft as NF
    print("== 1) zeta_zd 与 ncore.hurwitz_z_zd 比对 ==", flush=True)
    a = np.array([0.013, 0.277, 0.5, 0.731, 0.989])
    LOG, W, LW, Wk = make_hz(a)
    us = np.array([0.62 + 1.3j, 0.55 - 0.7j, 0.7 + 0.05j])
    Zref, Zdref = NC.hurwitz_z_zd(us, a)
    for j, u in enumerate(us):
        Z, Zd = zeta_zd(u, LOG, W, LW, Wk)
        e1 = np.max(np.abs(Z - Zref[:, j]))
        e2 = np.max(np.abs(Zd - Zdref[:, j]))
        print("   u=%s  |dZ|=%.2e  |dZd|=%.2e" % (u, e1, e2), flush=True)

    print("== 2) g_matrix: 多维 ifft vs ncore 直接模 N (P 矩阵，置换不变) ==", flush=True)
    for N in [194, 210, 2986, 30030]:
        ss = np.array([0.06 + 0.7j, 0.125 - 2.1j, 0.1 + 3.3j])
        ci = char_data(N)
        g, phiN = g_matrix(N, ss, charinfo=ci, direct=True)
        P1 = (2.0 / phiN) * (g @ g.conj().T)
        g2 = NC.g_paper_grid(N, ss) if N in (194, 210, 2986, 30030) else None
        if g2 is not None:
            P2 = (2.0 / float(NC.totient(N))) * (g2 @ g2.conj().T)
            print("   N=%-6d nch=%d/%d  max|P1-P2|=%.2e  |P1|=%.4f" %
                  (N, g.shape[1], g2.shape[1], np.abs(P1 - P2).max(), np.abs(P1).max()), flush=True)
        else:
            print("   N=%-6d nch=%d (skip direct)" % (N, g.shape[1]), flush=True)

    print("== 3) g_matrix: 2p 与 ncore_fft 群 FFT 路由比对 ==", flush=True)
    for N in [2986, 10006, 22054]:
        ss = np.array([0.06 + 0.7j, 0.125 - 2.1j])
        ci = char_data(N)
        g, phiN = g_matrix(N, ss, charinfo=ci, direct=True)
        P1 = (2.0 / phiN) * (g @ g.conj().T)
        gf = NF.g_paper_2p_fft(N // 2, ss)
        P2 = (2.0 / float(NC.totient(N))) * (gf @ gf.conj().T)
        print("   N=%-6d max|P1-P2|=%.2e" % (N, np.abs(P1 - P2).max()), flush=True)

    print("== 4) 完整 ||T|| 与 fastcore.build_fast 比对 (T=10,dt=0.1,α=1/logN) ==", flush=True)
    for N in [2986, 22054, 30030]:
        t0 = time.time()
        r = build_M(N)
        d = FC.build_fast(N, 1.0 / math.log(N), beta=BETA, T=T, dt=DT, gmode="auto")
        ev = np.linalg.eigvalsh(d["M"]); ref = float(np.abs(ev).max())
        print("   N=%-6d mine ||T||=%.8f  fastcore=%.8f  |Δ|=%.2e  c=%.4f  [%.1fs]" %
              (N, r["norm"], ref, abs(r["norm"] - ref),
               r["norm"] / r["delta"], time.time() - t0), flush=True)

    print("== 5) t 网格递推 + 剪枝 DFT vs 朴素 direct 路径 ==", flush=True)
    ts = np.arange(-T, T + 1e-9, DT); nt = len(ts)
    for N in [2986, 30030]:
        a = 1.0 / math.log(N)
        ss = np.concatenate([a + 1j * ts, BETA + 1j * ts])
        ci = char_data(N)
        t0 = time.time(); gr, _ = g_matrix(N, ss, charinfo=ci); t1 = time.time()
        gd, _ = g_matrix(N, ss, charinfo=ci, direct=True); t2 = time.time()
        print("   N=%-6d max|g_rec-g_dir|=%.2e (rel %.2e)  g_rec %.1fs / g_dir %.1fs" %
              (N, np.abs(gr - gd).max(),
               np.abs(gr - gd).max() / np.abs(gd).max(), t1 - t0, t2 - t1), flush=True)

    print("== 6) 素数幂模数 2p^2 / 2p^3：独立暴力特征表 (不用 char_data) ==", flush=True)
    for N in [98, 242, 50, 54]:        # 2·7², 2·11², 2·5², 2·3³
        ss = np.array([0.06 + 0.7j, 0.125 - 2.1j, 0.1 + 3.3j])
        ci = char_data(N)
        g, phiN = g_matrix(N, ss, charinfo=ci, direct=True)
        P1 = (2.0 / phiN) * (g @ g.conj().T)
        # 暴力：(Z/N)^* 循环（N=2p^k 时），找生成元 G，显式 CHI@Z
        m = N // 2
        phi = phiN
        G = None
        for cand in range(3, N, 2):
            if math.gcd(cand, N) != 1:
                continue
            x, o = 1, 0
            for t in range(1, 2 * phi + 2):
                x = x * cand % N
                if x == 1:
                    o = t
                    break
            if o == phi:
                G = cand
                break
        units = np.empty(phi, dtype=np.int64)
        x = 1
        for t in range(phi):
            units[t] = x
            x = x * G % N
        LOGb, Wb, LWb, Wkb = make_hz(units.astype(float) / N)
        js = np.arange(phi); js = js[js % 2 == 1]
        CHI = np.exp(2j * np.pi * np.outer(js, np.arange(phi)) / phi)
        Pb = np.zeros((len(ss), len(ss)), dtype=np.complex128)
        for iu, s in enumerate(ss):
            u = 0.5 + s
            Zb, Zdb = zeta_zd(u, LOGb, Wb, LWb, Wkb)
            Mb = CHI @ Zb; Mdb = CHI @ Zdb
            gb = Mdb / Mb - math.log(N)
            for ju, s2 in enumerate(ss):
                u2 = 0.5 + s2
                Z2, Zd2 = zeta_zd(u2, LOGb, Wb, LWb, Wkb)
                Mb2 = CHI @ Z2
                gb2 = (CHI @ Zd2) / Mb2 - math.log(N)
                Pb[iu, ju] = (2.0 / phi) * np.sum(gb * np.conj(gb2))
        print("   N=%-4d (m=%-5d phi=%-4d) max|P1-Pbrute|=%.2e  |P1|=%.4f" %
              (N, m, phi, np.abs(P1 - Pb).max(), np.abs(P1).max()), flush=True)

# ---------------------------------------------------------------------------
# scan
# ---------------------------------------------------------------------------
def build_N_list():
    """主链 (2p, 46 点) + 因子网格 (~27 点)。返回 [(N, family, tag)]。"""
    PR = LC.primes_upto(600000)
    recs = []
    # ---- 主链：N 从 3e3 到 1e6 对数均匀 46 点，N=2p
    for x in np.geomspace(3000, 1_000_000, 46):
        p = next_prime_near(x / 2.0, PR)
        if p < 3:
            continue
        N = 2 * p
        recs.append((N, "2p", "main"))
    # 去重并保持顺序
    seen = set(); main = []
    for r in recs:
        if r[0] not in seen:
            seen.add(r[0]); main.append(r)
    recs = main

    # ---- 因子网格：每个量级 × 类型
    targets = [1e4, 1e5, 1e6]
    for M in targets:
        # (a) 2p 参考点（与 2p 类型重复，作为同量级基准）
        for k in range(2):
            x = M * (0.75 + 0.5 * k)
            p = next_prime_near(x / 2.0, PR)
            if p > 3 and 2 * p not in seen:
                seen.add(2 * p); recs.append((2 * p, "2p", "grid_2p"))
        # (b) 2p^2：同 𝔖≈1.32，不同特征群/Λ 分布
        for k in range(3):
            x = M * (0.7 + 0.45 * k)
            p = next_prime_near(math.sqrt(x / 2.0), PR)
            N = 2 * p * p
            if p > 3 and N not in seen and N < 2_000_000:
                seen.add(N); recs.append((N, "2p2", "grid_2p2"))
        # (c) 2p^3
        for k in range(2):
            x = M * (0.8 + 0.4 * k)
            p = next_prime_near((x / 2.0) ** (1.0 / 3.0), PR)
            N = 2 * p ** 3
            if p > 3 and N not in seen and N < 2_000_000:
                seen.add(N); recs.append((N, "2p3", "grid_2p3"))
        # (d) 6p, 30p：提高 𝔖
        for (c, fname) in [(6.0, "2p3s"), (30.0, "2p3s5")]:
            for k in range(2):
                x = M * (0.75 + 0.4 * k)
                p = next_prime_near(x / c, PR)
                N = int(c) * p
                if p > 3 and N % 2 == 0 and N not in seen and N < 2_000_000:
                    seen.add(N); recs.append((N, fname, "grid_" + fname))
        # (e) 高合成 30030 p（最小 N≈5.1e5；小量级用 2310p=2·3·5·7·11·p 代替）
        c = 30030 if M >= 5e5 else 2310
        for k in range(1 if M < 5e5 else 2):
            x = M * (0.8 + 0.35 * k)
            p = next_prime_near(x / c, PR)
            # p 不能整除 c
            while c % p == 0:
                p = next_prime_near(p + 1, PR)
            N = c * p
            if p > 3 and N % 2 == 0 and N not in seen and N < 2_000_000:
                seen.add(N); recs.append((N, "highcomp", "grid_highcomp"))
    return recs

def do_scan(only=None):
    recs = build_N_list() if only is None else [(int(n), "adhoc", "one") for n in only]
    print("共 %d 个点；T=%g dt=%g beta=%g float64（与 129 点基线同配置）" %
          (len(recs), T, DT, BETA), flush=True)
    # 表头
    if not os.path.exists(CSV_PATH) or os.path.getsize(CSV_PATH) == 0:
        with open(CSV_PATH, "w", newline="") as f:
            csv.DictWriter(f, fieldnames=FIELDS).writeheader()
    done = set()
    if os.path.exists(CSV_PATH):
        with open(CSV_PATH) as f:
            for row in csv.DictReader(f):
                done.add((int(row["N"]), row["tag"]))
    for i, (N, fam, tag) in enumerate(recs):
        if (N, tag) in done:
            print("[%d/%d] N=%d (%s) 已存在，跳过" % (i + 1, len(recs), N, fam), flush=True)
            continue
        t0 = time.time()
        try:
            ci = char_data(N)
            rec = measure(N, fam, tag, charinfo=ci)
            with open(CSV_PATH, "a", newline="") as f:
                csv.DictWriter(f, fieldnames=FIELDS).writerow(rec)
            print("[%d/%d] N=%-8d %-9s %-13s S=%.4f phi2=%.0f ||T||=%.5f "
                  "c=%.4f rho=%.4f %s  %.1fs peak=%.0fMB" %
                  (i + 1, len(recs), N, fam, tag, rec["S"], rec["phi2"], rec["normT"],
                   rec["c"], rec["rho"], rec["domain"], time.time() - t0, rec["peak_mb"]),
                  flush=True)
        except Exception as e:
            print("[%d/%d] N=%d 失败: %r" % (i + 1, len(recs), N, e), flush=True)
            with open(os.path.join(HERE, "errors.log"), "a") as f:
                f.write("N=%d %r\n" % (N, e))

# ---------------------------------------------------------------------------
# fit
# ---------------------------------------------------------------------------
def linfit(x, y):
    """OLS y = a + b x，返回 a,b, se_b, 残差 σ, 95% 上界 b+1.96*se_b (单侧 95% 用 1.645)。"""
    x = np.asarray(x, float); y = np.asarray(y, float)
    n = len(x)
    A = np.vstack([np.ones(n), x]).T
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    a, b = coef
    resid = y - A @ coef
    s2 = resid @ resid / (n - 2) if n > 2 else 0.0
    Sxx = ((x - x.mean()) ** 2).sum()
    se_b = math.sqrt(s2 / Sxx) if Sxx > 0 else float("inf")
    sigma = math.sqrt(resid @ resid / n)
    return dict(intercept=a, slope=b, se_slope=se_b, sigma=sigma,
                ci95_upper=b + 1.96 * se_b, ci95_lower=b - 1.96 * se_b,
                one_sided95_upper=b + 1.645 * se_b, n=n,
                Sxx=float(Sxx), resid=resid.tolist())

def do_fit():
    if not os.path.exists(CSV_PATH):
        print("no csv"); return
    rows = []
    with open(CSV_PATH) as f:
        for r in csv.DictReader(f):
            try:
                r["N"] = int(r["N"]); r["c"] = float(r["c"])
                r["S"] = float(r["S"]); r["normT"] = float(r["normT"])
                r["loglogN"] = float(r["loglogN"]); r["logN"] = float(r["logN"])
                rows.append(r)
            except Exception:
                pass
    main2p = [r for r in rows if r["family"] == "2p"]
    formal = [r for r in main2p if r["N"] > E10]     # 正式判定只用论文域
    extra = [r for r in main2p if r["N"] <= E10]     # 外推/模拟，仅加杠杆臂
    x = [r["loglogN"] for r in formal]; y = [r["c"] for r in formal]
    fit = linfit(x, y) if len(x) >= 3 else None
    # 含小 N 的杠杆臂回归（单独报告）
    xa = [r["loglogN"] for r in main2p]; ya = [r["c"] for r in main2p]
    fit_all = linfit(xa, ya) if len(xa) >= 3 else None
    # 归一化 c·S^0.27
    yz = [r["c"] * r["S"] ** 0.27 for r in formal]
    fitz = linfit(x, yz) if len(x) >= 3 else None
    # 最大 c、单调性
    cmax = max(main2p, key=lambda r: r["c"])
    cformal = [r for r in formal]
    exceed = [r for r in cformal if r["c"] > 1.1547005]
    # 局部斜率 log μ_max vs log N（主链按 N 排序，相邻两点）
    main_sorted = sorted(main2p, key=lambda r: r["N"])
    slopes = []
    for a, b in zip(main_sorted, main_sorted[1:]):
        if b["N"] > a["N"]:
            slopes.append((math.log(b["normT"]) - math.log(a["normT"])) /
                          (math.log(b["N"]) - math.log(a["N"])))
    # matched-𝔖 对照：2p 族内 𝔖 都≈1.3203，按 N 十倍配对
    matched = []
    for r in main_sorted:
        for s in main_sorted:
            if 8.0 < s["N"] / r["N"] < 12.0 and abs(r["S"] - s["S"]) < 0.01:
                matched.append(dict(N1=r["N"], N2=s["N"], S1=r["S"], S2=s["S"],
                                    c1=r["c"], c2=s["c"], dc=s["c"] - r["c"]))
                break
    out = dict(
        config=dict(T=T, dt=DT, beta=BETA, dtype="float64", note="与 129 点基线同配置"),
        n_points_total=len(rows), n_main_2p=len(main2p),
        n_formal_N_gt_e10=len(formal), n_extrapolated=len(extra),
        fit_formal_c_vs_loglog=fit,
        fit_all_main_2p=fit_all,
        fit_normalized_cS027=fitz,
        max_c=dict(N=cmax["N"], c=cmax["c"], family=cmax["family"], domain=cmax["domain"]),
        n_c_exceed_1_1547_formal=len(exceed),
        exceed_Ns=[r["N"] for r in exceed],
        mean_c_formal=float(np.mean(y)) if y else None,
        std_c_formal=float(np.std(y)) if y else None,
        slope_log_mumax_vs_logN=dict(mean=float(np.mean(slopes)) if slopes else None,
                                     min=float(np.min(slopes)) if slopes else None,
                                     max=float(np.max(slopes)) if slopes else None,
                                     n=len(slopes)),
        matched_S_pairs=matched,
        threshold=dict(tight_S_c_max=2.0 / math.sqrt(3.0), margin=0.0147,
                       a_crit=0.0147 / (math.log(math.log(1e6)) - math.log(math.log(1e4)))),
    )
    # 判定
    a95 = fit["one_sided95_upper"] if fit else None
    sigma = fit["sigma"] if fit else None
    if fit is None:
        verdict = "未完成：论文域点数不足"
    elif exceed and len(exceed) >= 2 and all(
            exceed[i]["c"] <= exceed[i + 1]["c"] for i in range(len(exceed) - 1)):
        verdict = "FAIL：出现 c_N>1.1547 且随 N 上升"
    elif a95 >= 0.05:
        verdict = "FAIL：â 95% 上界 ≥ 0.05"
    elif sigma > 0.005:
        verdict = "未定：σ>0.005，10^6 不足以分辨 a≈0.05，需更大 N 或转任务 D 的 proxy"
    else:
        verdict = "PASS（数值）：â 95% 上界 < 0.05，支持 c 有界于 1.14，最紧 (S) 成立"
    out["verdict"] = verdict
    json.dump(out, open(FIT_PATH, "w"), indent=2, ensure_ascii=False)
    print(json.dumps({k: v for k, v in out.items() if k not in ("matched_S_pairs",)},
                     indent=2, ensure_ascii=False, default=str), flush=True)

# ---------------------------------------------------------------------------
if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["validate", "scan", "fit", "one"])
    ap.add_argument("rest", nargs="*")
    args = ap.parse_args()
    if args.cmd == "validate":
        do_validate()
    elif args.cmd == "scan":
        do_scan()
    elif args.cmd == "fit":
        do_fit()
    elif args.cmd == "one":
        ns = [int(x) for x in (args.rest[0].split(",") if args.rest else [])]
        do_scan(only=ns)
