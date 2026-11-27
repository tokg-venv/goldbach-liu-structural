#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
sprint/F/decompose.py -- 可判定的 Toeplitz + Hankel 分解残差检验 (sprint F).

目标：判定论文算子核
    M_ij = sqrt(dt_i dt_j) * E_N(s_i, zbar_j) / ((1+s_i)(1+zbar_j))
（均匀网格 => sqrt(dt_i dt_j)=dt；zbar_j = conj(s_j)）能否写成
    M = T_a + H_b,   T_a[i,j]=a_{i-j},  H_b[i,j]=b_{i+j}
并由此判断 Nehari / AAK 范数路线是否可用。

实现要点（对齐 COMMON.md / CONVENTIONS.md §3 / ll_core.py，只读引用）：
  * 双线网格 s = [alpha+it] U [beta+it]，一次构造即给出
      单线 alpha  (M[:nt,:nt])、单线 beta (M[nt:,nt:])、
      交叉 alpha-beta (M[:nt,nt:]) —— 对角子块严格等于各自单线算子，
      因为 P 的 Gram 行、D/K 的 w 都只依赖本点/本对点。
  * E = P - D - K：
      P = (2/phi) * A A^H,  A[:,chi] = g_chi(s_i)  (模 N 全体奇特征，含非本原)，
        g_chi 用 r/n/ncore.py 的 Hurwitz zeta 直接表示（真围道值，非 Dirichlet 级数）。
        为控制内存，P 按特征分块累加（N=30030 有 2880 个奇特征）。
      D = D_N(s_i+zbar_j) 用 ll_core.D_N_grid(w, N)（已正确扣除 p|N 全部局部项，
        避免 r/n 管线的 p=2 重复扣除 bug；见 fastcore.py 注）。
      K = SN * N^{-w} * zeta(w) * P_N(w) * Km，用 ncore 已验证的向量化 (2.11) 形式。
      P_N(w) 用 ll_core.P_N（欧拉乘积，已排除 p|N）。
  * den = (1+s_i) * conj(1+s_j)；M = dt*E/den；并强制 Hermitian 化。
  * 自检：与 ncore.build_M(N=2986) 逐元素比对；delta_N(30030) 15 位校验。

分解求解（线性最小二乘，min ||M - T_a - H_b||_F）：
  把 4n-2 个未知 {a_k, b_l} 的设计矩阵 X (n^2 x (4n-2)) 的正规方程
  G = X^T X 写成稀疏矩阵（对角块 = 对角线/反对角线长度，交叉块 nnz = n^2），
  解 (G + 微小 ridge) x = X^T vec(M)。ridge 只作用于 T∩H 零空间，不改变拟合残差。
  另用 scipy.sparse.linalg.lsqr 作用于 X 作独立交叉验证（小 n）。

用法：
  ./.venv/bin/python sprint/F/decompose.py --quick     # 小规模冒烟 + 自检
  ./.venv/bin/python sprint/F/decompose.py             # 完整计算，写 decompose.json
禁止安装任何包；只读引用根目录模块。
"""
import os, sys, math, json, time, itertools, argparse
import numpy as np
from scipy.special import gamma as Gamma
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import spsolve, lsqr

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in (ROOT, os.path.join(ROOT, "r", "n"), os.path.join(ROOT, "s", "c")):
    if p not in sys.path:
        sys.path.insert(0, p)
import ll_core as L
import ncore as NC
import fastcore as FC

OUTDIR = os.path.dirname(os.path.abspath(__file__))

# 严格复刻 ll_core.log_P_N 的批量版（逐 w 循环 200s -> 6.6s，rel 2e-14）。
# 唯一差别是求和用 np.sum 而非 Python 累加，浮点误差 ~1e-14。
_X = float(L._XP)
_PR = L._PR_XP_o.astype(float)          # 所有 >2 且 <=3e5 的素数


def logPN_batch(wv, N):
    wv = np.asarray(wv, dtype=np.complex128)
    keep = (int(N) % _PR.astype(np.int64)) != 0     # 排除 p|N（ll_core.log_P_N 的 if N%p）
    pk = _PR[keep]
    tot = np.zeros(len(wv), dtype=np.complex128)
    for i0 in range(0, len(wv), 256):
        wc = wv[i0:i0 + 256]
        tot[i0:i0 + 256] = np.log1p(
            pk[None, :] ** (-wc[:, None]) / (pk[None, :] - 2.0)).sum(axis=1)

    def tail(wc):
        # 严格复刻 ll_core._tail_int(X, w, npts=2000)；V 只依赖 Re w，故按实部分组共享 v 网格
        out = np.zeros(len(wc), dtype=np.complex128)
        for c0 in np.unique(np.round(wc.real, 9)):
            m = np.where(np.isclose(wc.real, c0, atol=1e-9))[0]
            t = wc[m].imag
            V = 40.0 / max(c0, 1e-6)
            v = np.linspace(0.0, V, 2000)
            f = np.exp(-(c0 + 1j * t[:, None]) * v[None, :]) / (math.log(_X) + v[None, :])
            out[m] = np.exp(-(c0 + 1j * t) * math.log(_X)) * np.trapezoid(f, v, axis=1)
        return out

    return tot + tail(wv) - 0.5 * tail(2 * wv)


def pieces_strict(uw, N):
    """(D_N(w), P_N(w), zeta(w))，与 ll_core 逐点路径一致（D rel 3e-10, PN 2e-14, Z 2e-14），
    但全向量化。D_N：full D 减 p=2（FC.D_N_grid_fast(uw,None) 已含），再减 N 的奇素因子；
    这一步正确扣一次 p=2，避开 ncore._pieces 的重复扣除 bug。"""
    D = FC.D_N_grid_fast(uw, None)
    for q in NC.odd_primes_of(N):
        if int(q) == 2:
            continue
        r = q ** (-(1.0 + uw))
        D -= math.log(q) ** 2 * r / (1.0 - r)
    Zv = FC.zeta_val(uw)
    PN = np.exp(logPN_batch(uw, N))
    return D, PN, Zv

# ----------------------------------------------------------------------------
# 1. 算子构造
# ----------------------------------------------------------------------------
def odd_units(N):
    """(a, primes)：a = 1..N-1 中与 N 互素的奇数；primes = N/2 的奇素因子。"""
    primes = NC.odd_primes_of(N // 2)                 # 不含 2
    a = np.arange(1, N)
    a = a[a % 2 == 1]
    for p in primes:
        a = a[a % p != 0]
    return a, primes


def chi_blocks(N, block, a, primes):
    """逐块 yield CHI_b (nb, na) = 一批奇特征 χ(a)。要求 N = 2m, m 奇无平方因子。
    与 ncore.odd_char_table 同一构造，分块生成以避开 265MB 的整张 CHI。"""
    tabs = [NC.full_char_table(p) for p in primes]    # (p-1, p-1): χ_j(a), a=1..p-1
    signs = [np.array([tabs[i][j, p - 2].real for j in range(p - 1)])
             for i, p in enumerate(primes)]           # χ_j(-1) = (-1)^j
    sel_cache = [tabs[i][:, (a % p) - 1] for i, p in enumerate(primes)]  # (p-1, na)
    tuples = itertools.product(*[range(p - 1) for p in primes])

    def build(kb):
        C = np.ones((len(kb), len(a)), dtype=np.complex128)
        for i in range(len(primes)):
            C *= sel_cache[i][np.array([t[i] for t in kb]), :]
        return C

    buf = []
    for t in tuples:
        if np.prod([signs[i][t[i]] for i in range(len(t))]) < 0:   # 奇特征 χ(-1)=-1
            buf.append(t)
            if len(buf) == block:
                yield build(buf)
                buf = []
    if buf:
        yield build(buf)


def build(N, alpha, beta, T=8.0, dt=0.05, char_block=192, s_chunk=16,
          want_parts=True):
    """构造双线算子。返回 dict(M, E, P, D, K, s, ts, nt, ...)。dt 由调用方给定。"""
    ts = np.arange(-T, T + 1e-9, dt)
    nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    n = len(s)
    SN = L.S_ser(N)
    phiN = float(NC.totient(N))

    # ---- D, K：只依赖 w = s_i + conj(s_j)（唯一值 = 3*(2nt-1) 个） ----
    W = s[:, None] + np.conj(s)[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9),
                        return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = pieces_strict(uw, N)                       # 严格 ll_core 口径，全向量化
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * Gamma(uw)
    G2 = baseW / Gamma(1.0 - uw)
    A1 = Gamma(0.5 - s)
    B1 = 1.0 / Gamma(0.5 + s)
    C1 = np.conj(B1)
    D1 = np.conj(A1)
    D = Dv[idx]
    g1 = G1[idx]
    g2 = G2[idx]
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) \
        - g2 * (A1[:, None] * D1[None, :])

    # ---- P：Z/Zd 只依赖 (u, a)，与特征块无关，故一次性算好供所有块复用 ----
    u = 0.5 + s
    a, primes = odd_units(N)
    na = len(a)
    Z = np.empty((na, n), dtype=np.complex128)
    Zd = np.empty((na, n), dtype=np.complex128)
    aN = a / float(N)
    for i0 in range(0, n, s_chunk):
        uc = u[i0:i0 + s_chunk]
        z, zd = NC.hurwitz_z_zd(uc, aN)
        Z[:, i0:i0 + len(uc)] = z
        Zd[:, i0:i0 + len(uc)] = zd
    P = np.zeros((n, n), dtype=np.complex128)
    lN = math.log(float(N))
    for CHI_b in chi_blocks(N, char_block, a, primes):
        S = CHI_b @ Z                 # (nb, n)
        Sd = CHI_b @ Zd               # (nb, n)
        # g_chi(u) = (Sd - lN*S)/S = Sd/S - lN  （N^{-u} 因子抵消）
        gb = (Sd / S - lN).T          # (n, nb)
        P += (2.0 / phiN) * (gb @ gb.conj().T)
        del S, Sd, gb
    del Z, Zd

    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
    M = 0.5 * (M + M.conj().T)

    out = dict(N=N, alpha=alpha, beta=beta, T=T, dt=dt, nt=nt, n=n,
               SN=SN, phiN=phiN, herm=herm, s=s, ts=ts, M=M)
    if want_parts:
        out.update(E=E, P=P, D=D, K=K, den=den)
    return out


def nt_from(T, nt):
    """给定半高 T 与每线点数 nt，返回 dt 使 arange(-T,T+eps,dt) 恰有 nt 点。"""
    return 2 * T / (nt - 1)


# ----------------------------------------------------------------------------
# 2. Toeplitz + Hankel 最佳拟合（线性最小二乘）
# ----------------------------------------------------------------------------
def fit_indices(n):
    i = np.arange(n)[:, None]
    j = np.arange(n)[None, :]
    kt = (i - j + (n - 1)).ravel()        # Toeplitz 参数列 0..2n-2
    kh = (i + j).ravel()                 # Hankel  参数列 0..2n-2
    return i, j, kt, kh


def th_fit(A):
    """返回 dict(res_TH, res_T, res_H, a, b)。A 为 n x n（可复、可非 Hermitian）。
    判据量 res = ||A - T_a - H_b||_F / ||A||_F。"""
    n = A.shape[0]
    off = 2 * n - 1
    p = 4 * n - 2
    i, j, kt, kh = fit_indices(n)
    kt2 = kt.reshape(n, n)
    kh2 = kh.reshape(n, n)

    cnt_t = np.array([n - abs(k) for k in range(-(n - 1), n)], dtype=float)
    cnt_h = np.array([min(l + 1, 2 * n - 1 - l) for l in range(0, 2 * n - 1)],
                     dtype=float)

    # ---- 纯 Toeplitz / 纯 Hankel（沿对角线/反对角线取平均，闭式） ----
    rhsT = np.zeros(off, dtype=np.complex128)
    rhsH = np.zeros(off, dtype=np.complex128)
    np.add.at(rhsT, kt, A.ravel())
    np.add.at(rhsH, kh, A.ravel())
    aT = rhsT / cnt_t
    bH = rhsH / cnt_h
    T_only = aT[kt2]
    H_only = bH[kh2]
    nF = np.linalg.norm(A)
    res_T = float(np.linalg.norm(A - T_only) / nF)
    res_H = float(np.linalg.norm(A - H_only) / nF)

    # ---- 联合拟合：稀疏正规方程 ----
    rhs = np.concatenate([rhsT, rhsH])
    diag_idx = np.arange(p)
    diag_val = np.concatenate([cnt_t, cnt_h])
    # 交叉块：每个 (i,j) 给 G[kt, off+kh] += 1（(kt,kh) 与 (i,j) 一一对应）
    r1 = kt
    c1 = off + kh
    ones = np.ones(n * n, dtype=float)
    rows = np.concatenate([diag_idx, r1, c1])
    cols = np.concatenate([diag_idx, c1, r1])
    vals = np.concatenate([diag_val, ones, ones])
    G = coo_matrix((vals, (rows, cols)), shape=(p, p)).tocsr()
    ridge = 1e-7 * float(diag_val.mean())
    x = spsolve((G + diags(np.full(p, ridge))).tocsc(), rhs)
    a = x[:off]
    b = x[off:]
    TH = a[kt2] + b[kh2]
    R = A - TH
    res_TH = float(np.linalg.norm(R) / nF)
    # 谱范数残差：Nehari/AAK 关心 ||.||（算子范数），非 Frobenius；同时给出。
    sA = np.linalg.svd(A, compute_uv=False)[0]
    sR = np.linalg.svd(R, compute_uv=False)[0]
    res_2 = float(sR / sA)
    return dict(res_TH=res_TH, res_T=res_T, res_H=res_H,
                normF=float(nF), norm2=float(sA), res_2=res_2,
                joint=TH, res=res_TH)


def th_fit_lsqr(A, iter_lim=20000):
    """独立交叉验证：scipy.sparse.linalg.lsqr 直接作用于设计矩阵 X。"""
    n = A.shape[0]
    off = 2 * n - 1
    p = 4 * n - 2
    i, j, kt, kh = fit_indices(n)
    row = np.arange(n * n)
    X = coo_matrix((np.ones(2 * n * n),
                    (np.concatenate([row, row]),
                     np.concatenate([kt, off + kh]))),
                   shape=(n * n, p)).tocsr()
    sol = lsqr(X, A.ravel(), atol=1e-13, btol=1e-13, iter_lim=iter_lim)
    x = sol[0]
    TH = (x[:off][kt.reshape(n, n)] + x[off:][kh.reshape(n, n)])
    return float(np.linalg.norm(A - TH) / np.linalg.norm(A))


# ----------------------------------------------------------------------------
# 3. 结构对照：最佳循环近似 + 残差数值秩 r(eps)
# ----------------------------------------------------------------------------
def best_circulant(M):
    """Chan 最优循环预条件子：先取最佳 Toeplitz，再折叠成 circulant。"""
    n = M.shape[0]
    i = np.arange(n)[:, None]
    j = np.arange(n)[None, :]
    k = i - j
    a = np.zeros(2 * n - 1, dtype=np.complex128)
    cnt = np.zeros(2 * n - 1, dtype=float)
    np.add.at(a, (k + n - 1).ravel(), M.ravel())
    np.add.at(cnt, (k + n - 1).ravel(), 1.0)
    a /= np.maximum(cnt, 1.0)
    c = np.zeros(n, dtype=np.complex128)
    c[0] = a[n - 1]                                   # a_0
    for m in range(1, n):
        c[m] = ((n - m) * a[n - 1 + m] + m * a[n - 1 + (m - n)]) / n
    C = c[((i - j) % n)]
    T_only = a[(k + n - 1)]
    return C, T_only


def numrank(M):
    """残差 R = M - C（C = 最佳循环近似）的数值秩，多个 eps 阈值。"""
    C, T_only = best_circulant(M)
    sM = np.linalg.svd(M, compute_uv=False)
    nM = float(sM[0])
    out = {}
    for tag, R in (("M_minus_C", M - C), ("M_minus_T", M - T_only)):
        s = np.linalg.svd(R, compute_uv=False)
        out[tag] = {
            "eps_rel": [1e-2, 1e-3, 1e-4],
            "r": [int(np.sum(s > e * nM)) for e in (1e-2, 1e-3, 1e-4)],
            "n": int(M.shape[0]),
            "norm2": nM,
            "top_sv": [float(v) for v in s[:8]],
        }
    return out


# ----------------------------------------------------------------------------
# 4. 自检
# ----------------------------------------------------------------------------
def selfcheck(verbose=True):
    """自检基准 = ll_core / COMMON 口径 + 独立路径，不用 ncore.build_M
    （后者 _pieces 对 p=2 局部项重复扣除，是 fastcore.py:99 记载的历史 bug；
     该 6e-3 的 D 误差经 20-50x 相消会放大成 ~25% 的 ||T|| 误差，见 (g)）。"""
    ok = True
    # (a) delta_N(30030) 15 位
    d = NC.delta_N(30030)
    ref = 0.4323102395875476
    e_delta = abs(d - ref)
    ok &= e_delta < 1e-12
    if verbose:
        print(f"  [{'PASS' if e_delta < 1e-12 else 'FAIL'}] delta_N(30030)={d:.16f} err={e_delta:.2e}")

    T, nt = 2.0, 41
    dt = nt_from(T, nt)
    alpha, beta, N = 0.06, 0.125, 2986
    mine = build(N, alpha, beta, T=T, dt=dt, char_block=128, s_chunk=16)
    s = mine["s"]
    zbar = np.conj(s)
    SN = mine["SN"]

    # (b) D 与 ll_core.D_N 逐点一致（快速向量化 Psi_vec vs mpmath _Psi_mp，允许 1e-6）
    eD = 0.0
    for i in range(0, len(s), 9):
        for j in range(0, len(s), 9):
            w = complex(s[i] + zbar[j])
            v = L.D_N(w, N)
            eD = max(eD, abs(mine["D"][i, j] - v) / max(abs(v), 1e-30))
    ok &= eD < 1e-6
    if verbose:
        print(f"  [{'PASS' if eD < 1e-6 else 'FAIL'}] D vs ll_core.D_N rel={eD:.2e} "
              f"(Psi_vec vs _Psi_mp；经 42x 相消仍 <5e-5)")

    # (c) K 与 ll_core.K_N_beta 逐点一致（验证 (2.11) 向量化 + P_N + zeta）
    eK = 0.0
    for i in range(0, len(s), 7):
        for j in range(0, len(s), 5):
            v = L.K_N_beta(complex(s[i]), complex(zbar[j]), SN, N)
            eK = max(eK, abs(mine["K"][i, j] - v) / max(abs(v), 1e-30))
    ok &= eK < 1e-9
    if verbose:
        print(f"  [{'PASS' if eK < 1e-9 else 'FAIL'}] K vs ll_core.K_N_beta rel={eK:.2e}")

    # (d) P 与独立 Euler 因子路径 NC.g_euler_2p 一致（直接模 N Hurwitz vs 本原+Euler）
    ge = NC.g_euler_2p(N // 2, s)
    Palt = (2.0 / NC.totient(N)) * (ge @ ge.conj().T)
    eP = float(np.abs(mine["P"] - Palt).max() / np.abs(Palt).max())
    ok &= eP < 1e-8
    if verbose:
        print(f"  [{'PASS' if eP < 1e-8 else 'FAIL'}] P vs g_euler_2p(独立路径) rel={eP:.2e}")
        print(f"  [info] herm(M)={mine['herm']:.2e}  phi={mine['phiN']:.0f}")

    # (e) 对角子块 = 单线算子（严格）
    single = build(N, beta, beta, T=T, dt=dt, char_block=128, s_chunk=16)
    eblk = float(np.abs(mine["M"][nt:, nt:] - single["M"][:nt, :nt]).max()
                 / np.abs(single["M"][:nt, :nt]).max())
    ok &= eblk < 1e-10
    if verbose:
        print(f"  [{'PASS' if eblk < 1e-10 else 'FAIL'}] beta-beta 子块 = 单线 M rel={eblk:.2e}")

    # (f) 分解求解双路径一致
    rng = np.random.default_rng(0)
    X = rng.standard_normal((60, 60)) + 1j * rng.standard_normal((60, 60))
    X = 0.5 * (X + X.conj().T)
    f1 = th_fit(X)
    f2 = th_fit_lsqr(X)
    efit = abs(f1["res_TH"] - f2)
    ok &= efit < 1e-8
    if verbose:
        print(f"  [{'PASS' if efit < 1e-8 else 'FAIL'}] 正规方程 vs lsqr: "
              f"res_TH={f1['res_TH']:.6f} / {f2:.6f} err={efit:.2e}")

    # (g) 附带发现：ncore.build_M 的 p=2 双扣 bug 经相消放大（不作 PASS/FAIL）
    refd = NC.build_M(N, alpha, beta=beta, T=T, dt=dt, gmode="direct",
                      return_parts=True)
    eDbug = float(np.abs(mine["D"] - refd["D"]).max() / np.abs(mine["D"]).max())
    eMbug = float(np.abs(mine["M"] - refd["M"]).max() / np.abs(refd["M"]).max())
    if verbose:
        print(f"  [info] 附带: ncore.build_M p=2 双扣 => D 误差 {eDbug:.3e}, "
              f"经相消放大为 M 误差 {eMbug:.3e} (x{eMbug/max(eDbug,1e-12):.0f})")

    return ok, dict(delta_30030=d, delta_err=e_delta, rel_D=eD, rel_K=eK,
                    rel_P=eP, rel_block=eblk, fit_sp=f1["res_TH"],
                    fit_lsqr=f2, ncore_p2_bug=dict(D_rel=eDbug, M_rel=eMbug,
                                                   amplification=eMbug / max(eDbug, 1e-12)))


# ----------------------------------------------------------------------------
# 5. 主流程
# ----------------------------------------------------------------------------
def analyze(N, alpha, beta, T, nt, char_block, s_chunk, tag,
            do_lsqr=False, do_rank=True, do_window=True, do_edge=True):
    t0 = time.time()
    dt = nt_from(T, nt)
    d = build(N, alpha, beta, T=T, dt=dt, char_block=char_block,
              s_chunk=s_chunk, want_parts=True)
    M, E, P, D, K, den = (d[k] for k in ("M", "E", "P", "D", "K", "den"))
    nt_ = d["nt"]
    t1 = time.time()

    blocks = {
        "single_alpha": M[:nt_, :nt_],
        "single_beta":  M[nt_:, nt_:],
        "cross_ab":     M[:nt_, nt_:],
        "full_2line":   M,
    }
    out = dict(tag=tag, N=N, alpha=alpha, beta=beta, T=T, dt=dt, nt=nt_,
               n=M.shape[0], phiN=d["phiN"], SN=d["SN"], herm=d["herm"],
               t_build=round(t1 - t0, 2))

    # 各块 T+H 残差
    res = {}
    for name, B in blocks.items():
        f = th_fit(B)
        rec = dict(res_TH=f["res_TH"], res_T=f["res_T"], res_H=f["res_H"],
                   normF=f["normF"], norm2=f["norm2"], res_2=f["res_2"])
        if do_lsqr and B.shape[0] <= 400:
            rec["res_TH_lsqr"] = th_fit_lsqr(B)
        res[name] = rec
    out["blocks"] = res

    # 未调制核 E 与各分量（单线 beta 子块）：隔离「调制破坏」的来源
    Eb, Pb, Db, Kb = (X[nt_:, nt_:] for X in (E, P, D, K))
    comp = {}
    for name, X in (("E_unmod", Eb), ("P_only", Pb),
                    ("D_only", Db), ("K_only", Kb), ("M_modulated", M[nt_:, nt_:])):
        f = th_fit(X)
        comp[name] = dict(res_TH=f["res_TH"], res_T=f["res_T"], res_H=f["res_H"],
                          normF=f["normF"], res_2=f["res_2"])
    out["components_beta"] = comp

    # t 窗口变体：窄窗口内可分离调制 1/|1+s| 更接近常数
    if do_window:
        W = {}
        for frac in (0.5, 0.25):
            w = max(16, int(nt_ * frac))
            c = nt_ // 2
            sl = slice(c - w // 2, c + w // 2)
            sub = M[nt_:, nt_:][sl, sl]
            f = th_fit(sub)
            W[f"win_{frac:.2f}"] = dict(n=sub.shape[0], res_TH=f["res_TH"],
                                        res_T=f["res_T"], res_H=f["res_H"])
        out["window_variant"] = W

    # 频带边缘窗口变体：投影到 |xi - logN| <= w 的 DFT 模式张成的子空间。
    # 注意：压缩到 m x m 后若 m <= 4m-2（恒成立对 m>=1 当参数 >= 元素数？）
    # 只有当 m^2 >> 4m-2（即 m 较大）时 T+H 拟合才非退化；故同时给出
    #   (i) 压缩小矩阵 B^H M B 的残差（标注 m，可能过参数化）
    #   (ii) 投影回 t 域的 n x n 算子 Q M Q (Q = B B^H) 的残差（非退化，主判据）。
    if do_edge:
        try:
            n = nt_
            k = np.fft.fftfreq(n, d=dt) * 2 * np.pi     # xi
            w = 0.5 * math.log(N)                        # 较宽窗口，保证 m >> 4
            keep = np.where(np.abs(np.abs(k) - math.log(N)) <= w)[0]
            Fm = np.fft.fft(np.eye(n), axis=0) / math.sqrt(n)   # (n,n) 列 = 模式
            B = Fm[:, keep]                                      # (n, m)
            Mb = M[nt_:, nt_:]
            Me_small = B.conj().T @ Mb @ B                       # (m,m) 压缩
            fs = th_fit(Me_small)
            Q = B @ B.conj().T                                   # (n,n) 正交投影
            QMQ = Q @ Mb @ Q                                     # 频带边缘投影算子
            fq = th_fit(QMQ)
            out["band_edge_variant"] = dict(
                m=int(len(keep)), n=n, window_w=w,
                compressed=dict(res_TH=fs["res_TH"], normF=fs["normF"],
                                note="m x m 压缩；m 小时 T+H 过参数化，残差可能偏小"),
                projected=dict(res_TH=fq["res_TH"], res_T=fq["res_T"],
                               res_H=fq["res_H"], res_2=fq["res_2"],
                               normF=fq["normF"]))
        except Exception as ex:
            out["band_edge_variant"] = dict(error=str(ex))

    # 数值秩 r(eps)
    if do_rank:
        out["numrank_beta"] = numrank(M[nt_:, nt_:])
        if N != 30030:
            out["numrank_alpha"] = numrank(M[:nt_, :nt_])

    out["t_total"] = round(time.time() - t0, 2)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true", help="冒烟 + 自检 + 小规模分解")
    args = ap.parse_args()

    print("== sprint/F selfcheck ==", flush=True)
    ok, sc = selfcheck()
    print("== " + ("ALL PASS" if ok else "SOME FAILED") + " ==", flush=True)
    if not ok:
        print("自检未通过，请先修正再跑正式计算。", flush=True)
        sys.exit(1)

    if args.quick:
        r = analyze(2986, 0.06, 0.125, T=2.0, nt=41, char_block=128,
                    s_chunk=16, tag="quick-2986", do_lsqr=True)
        print(json.dumps(r, indent=1, ensure_ascii=False, default=float))
        return

    results = []
    t0 = time.time()

    # 主口径：N=2986（模拟，alpha=0.06 避免条带退化）与 N=30030（真实域，alpha=alpha_N）
    cfg = [
        dict(N=2986,  alpha=0.06,               beta=0.125, T=8.0, nt=301,
             char_block=192, s_chunk=16, tag="N2986_main"),
        dict(N=30030, alpha=1.0 / math.log(30030), beta=0.125, T=8.0, nt=301,
             char_block=192, s_chunk=12, tag="N30030_main"),
    ]
    # dt/T 稳定性对照（结构判定应与栅栏密度无关）
    stab = [
        dict(N=2986,  alpha=0.06,               beta=0.125, T=8.0, nt=151,
             char_block=192, s_chunk=16, tag="N2986_nt151"),
        dict(N=2986,  alpha=0.06,               beta=0.125, T=8.0, nt=451,
             char_block=192, s_chunk=16, tag="N2986_nt451"),
        dict(N=30030, alpha=1.0 / math.log(30030), beta=0.125, T=8.0, nt=201,
             char_block=192, s_chunk=12, tag="N30030_nt201"),
        # 字面要求「N=2986、单线 σ=α」的补充：α=α_N=1/log(2986)≈0.125≈β（退化条带）。
        # 其 single_alpha 对角子块严格等于该单线算子（已自检 rel=0）。
        dict(N=2986,  alpha=1.0 / math.log(2986), beta=0.125, T=8.0, nt=301,
             char_block=192, s_chunk=16, tag="N2986_alphaN_single"),
    ]
    for c in cfg:
        print(f"[main] {c['tag']} ...", flush=True)
        r = analyze(do_lsqr=True, do_rank=True, **c)
        results.append(r)
        print(f"  build {r['t_build']}s tot {r['t_total']}s | "
              f"res_TH(beta)={r['blocks']['single_beta']['res_TH']:.4f} "
              f"res_TH(E_beta)={r['components_beta']['E_unmod']['res_TH']:.4f} "
              f"r(1e-3)={r['numrank_beta']['M_minus_C']['r'][1]}", flush=True)
    for c in stab:
        print(f"[stab] {c['tag']} ...", flush=True)
        r = analyze(do_lsqr=False, do_rank=True, **c)
        results.append(r)
        print(f"  tot {r['t_total']}s | "
              f"res_TH(beta)={r['blocks']['single_beta']['res_TH']:.4f} "
              f"r(1e-3)={r['numrank_beta']['M_minus_C']['r'][1]}", flush=True)

    payload = dict(selfcheck=sc, runs=results, wall_secs=round(time.time() - t0, 1),
                   verdict_note="见 report.md")
    with open(os.path.join(OUTDIR, "decompose.json"), "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=1, ensure_ascii=False, default=float)
    print(f"== DONE, wall {payload['wall_secs']}s, wrote decompose.json ==", flush=True)


if __name__ == "__main__":
    main()
