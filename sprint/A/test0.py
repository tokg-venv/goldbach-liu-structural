#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
sprint/A/test0.py -- Test #0: 两页注记 §3 结构恒等式在「论文真实配置」下的独立表示复核。

配置（team-lead 指定）：
  N = 22054 (=2*11027, 2p 型) 与 N = 30030 (=2*3*5*7*11*13, 高合成)
  alpha = 1/log N, beta = 1/8, Gamma_N = {alpha+it} U {beta+it}
  Xi = log(N/2) - 1   与   log(N/2) - 0.1   （两档均满足 e^Xi < N/2）
  psi = 光滑 bump exp(-1/(1-(tau/Xi)^2)) 支撑 |tau|<=Xi
  h(s) = (1/sqrt(2pi)) int_{-Xi}^{Xi} psi(tau) e^{s tau} d tau  （tau-带限整函数）

路径 A（模型侧，独立表示一）
  H(n) = sqrt(2pi) n sum_{c in {alpha,beta}} int_{-Xi}^{-log n} conj(psi(tau)) e^{(1+2c) tau} d tau
         （阶跃公式；n>=e^Xi 时精确为 0）
  <D>_A = sum_{(n,N)=1} Lambda^2(n)/n |H(n)|^2
  <P>_A = (2/phi) sum_{chi odd mod N} |A_chi|^2,
           A_chi = -sum_{(n,N)=1} Lambda(n) chi(n) n^{-1/2} H(n)   （chi-正交性模型）
  <K>_A = 0   （(2.11) 三条 Beta 积分的尺度条件，见 proof.md；解析结论）
  <T>_A = <P>_A - <D>_A - <K>_A

路径 B（真算子侧，独立表示二）
  真 g_chi(s) = (L'/L)(1/2+s, chi mod N)，含全部非本原修正：
    - N=2p:  g = g_prim(Hurwitz, 群 FFT) + e_chi(1/2+s),
             e_chi(u) = chi(2) log2 / (2^u - chi(2))    （显式 Euler 因子，非 Dirichlet 截断）
    - 一般 N: L(u,chi) = N^{-u} sum_{a in (Z/N)^*} chi(a) zeta(u,a/N)（模 N Hurwitz，
             自动含全部非本原 Euler 因子），(L'/L) = [sum chi zeta']/[sum chi zeta] - log N
  一律在 Gamma_N 的复点上取值；禁止 Dirichlet 级数截断。
  J_chi = sum_{c} int conj(h(c+it))/(1+c+it) g_chi(c+it) dt
  <P>_B = (2/phi) sum_chi |J_chi|^2
  <D>_B = 双积分 int int D_N(s+zbar)/((1+s)(1+zbar)) h(z) conj(h(s)) |dz||ds|
          D_N 用 ll_core.D_N_grid（解析延拓，Psi 级数）；Toeplitz(只依赖 t-u) + FFT 卷积
  <K>_B = 同型双积分，K_N 用 (2.12) 显式核
          S(N)(pi/N)^w P_N(w) zeta(1-w) X_1(s) X_1(zbar),  w=s+zbar
  <T>_B = <P>_B - <D>_B - <K>_B

判据：|A-B|/A < 1e-6 且 <K> ~ 0 => §3 PASS。

按 chi 分块（每块 <=160 行），不构造 (ns x nch) 大矩阵；t 块流式，符合 COMMON 内存上限。

用法：
  ./.venv/bin/python sprint/A/test0.py                 # 全量
  ./.venv/bin/python sprint/A/test0.py --core-only     # 只算 <P>/<D>_A（跳过 Toeplitz <D>/<K>_B）
  ./.venv/bin/python sprint/A/test0.py --case 22054 0 # 单点调试
"""
import sys, os, math, json, time, itertools, argparse
import numpy as np

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for _d in (ROOT, os.path.join(ROOT, "r", "n"), os.path.join(ROOT, "audit", "a")):
    if _d not in sys.path:
        sys.path.insert(0, _d)
import ll_core as LC
import ncore as NC
import ncore_fft as NF
from scipy.special import gamma as Gamma, loggamma
from scipy.interpolate import CubicSpline
from scipy.integrate import cumulative_trapezoid

BETA = 0.125
XI_OFFSETS = (1.0, 0.1)          # Xi = log(N/2) - offset
GRID = dict(T=60.0, dt=0.05)     # 主网格；稳定性对照见 STAB_GRIDS
STAB_GRIDS = [dict(T=40.0, dt=0.10), dict(T=60.0, dt=0.05),
              dict(T=80.0, dt=0.05), dict(T=60.0, dt=0.025)]
CHI_BLOCK = 160                  # 每块 chi 行数：(160, na<=5760) ~15MB complex128
TBLOCK = 16                      # 一般 N 的 t 块
TBLOCK_2P = 128                  # 2p 的 FFT 路线 t 块
NTAU = 8001                      # h(s) 的 tau 网格
NTAU_STEP = 20001                # 阶跃公式累积积分的 tau 网格


# ---------------------------------------------------------------- bump / h
def simpson_weights(nt, dt):
    """复合 Simpson 权重（nt 需为奇数）：O(dt^4) 积分，替代 trapezoid 的 O(dt^2)。"""
    assert nt % 2 == 1, f"nt={nt} 必须为奇数"
    w = np.ones(nt)
    w[1:-1:2] = 4.0
    w[2:-1:2] = 2.0
    return w * (dt / 3.0)


def psi_bump(tau, Xi):
    o = np.zeros_like(tau)
    m = np.abs(tau) < Xi
    o[m] = np.exp(-1.0 / (1.0 - (tau[m] / Xi) ** 2))
    return o


def build_h(Xi, ts, sigmas, ntau=NTAU):
    """h(sigma+it) = (1/sqrt(2pi)) int psi(tau) e^{s tau} d tau, 按 t 分块避免大矩阵。"""
    tau = np.linspace(-Xi, Xi, ntau)
    ps = psi_bump(tau, Xi)
    dtau = tau[1] - tau[0]
    w = np.full(ntau, dtau); w[0] *= 0.5; w[-1] *= 0.5
    hs = np.empty((len(sigmas), len(ts)), np.complex128)
    for i, sg in enumerate(sigmas):
        v = ps * w * np.exp(sg * tau)
        out = np.empty(len(ts), np.complex128)
        for i0 in range(0, len(ts), 256):
            tc = ts[i0:i0 + 256]
            out[i0:i0 + len(tc)] = (np.exp(1j * np.outer(tc, tau)) @ v) / math.sqrt(2 * math.pi)
        hs[i] = out
    return hs


def H_num_all(ns, hs, ts, sigmas, wq):
    """H(n) 的 Gamma_N 直接数值积分（Simpson 权重 wq），与阶跃公式 step_H 独立。
    分 n 块避免 (n_nz, nt) 大矩阵。"""
    ns = np.asarray(ns, dtype=float)
    ln = np.log(ns)
    out = np.zeros(len(ns), np.complex128)
    for j, c in enumerate(sigmas):
        fac = np.conj(hs[j]) / (1 + c + 1j * ts) * wq
        for i0 in range(0, len(ns), 256):
            nb = ns[i0:i0 + 256]
            F = np.exp(-1j * np.outer(ln[i0:i0 + 256], ts))
            out[i0:i0 + len(nb)] += nb ** (-c) * (F @ fac)
    return out


def step_H(ns, Xi, sigmas, ntau=NTAU_STEP):
    """阶跃公式 H(n)（解析积分 + 三次样条插值到精确端点 -log n）。"""
    tau = np.linspace(-Xi, Xi, ntau)
    ps = psi_bump(tau, Xi)
    ns = np.asarray(ns, dtype=float)
    out = np.zeros(len(ns), np.complex128)
    inside = ns < math.exp(Xi)
    x = -np.log(ns[inside])
    for c in sigmas:
        f = ps * np.exp((1 + 2 * c) * tau)
        F = cumulative_trapezoid(f, tau, initial=0.0)
        cs = CubicSpline(tau, F)
        out[inside] += math.sqrt(2 * math.pi) * ns[inside] * cs(x)
    return out


# ---------------------------------------------------------------- Lambda(n)
def lambda_table(nmax):
    Lam = np.zeros(nmax + 1)
    for q in LC.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam


# ---------------------------------------------------------------- chi 表（按块）
def chi_setup(N):
    """返回 (a_res, chi_blocks, meta, nch, phiN)。

    对 N=2p（p 大）用离散对数表按块生成 chi(n)，绝不构造 (p-1)x(p-1) 全表；
    对 N=30030（小素因子）用 CRT 小表，按 chi 块生成 (nb, na) 子块。
    meta = (kind, primes, keep, tables)。
    """
    m = N // 2
    primes = [int(p) for p in NC.odd_primes_of(m)]     # 奇素因子（N=2m, m 奇 squarefree）
    phiN = NC.totient(N)
    if len(primes) == 1 and primes[0] > 100:
        p = primes[0]
        g = LC.primitive_root(p)
        logt = np.zeros(p, np.int64); x = 1
        for k in range(p - 1):
            logt[x] = k; x = (x * g) % p
        keep = [(j,) for j in range(1, p - 1, 2)]      # 奇 j  <=> chi(-1)=-1
        nch = len(keep)
        assert nch == phiN // 2
        return None, [], ('logt', primes, keep, (logt, p)), nch, phiN
    tabs = [NC.full_char_table(p) for p in primes]     # (p-1, p-1), 行 j / 列 a-1（小表）
    a = np.arange(1, N); a = a[a % 2 == 1]
    for p in primes:
        a = a[a % p != 0]
    signs = [np.real(tabs[i][:, p - 2]) for i, p in enumerate(primes)]  # chi_j(-1)=(-1)^j
    tuples = list(itertools.product(*[range(p - 1) for p in primes]))
    keep = [t for t in tuples if math.prod(signs[i][t[i]] for i in range(len(primes))) < 0]
    nch = len(keep)
    assert nch == phiN // 2, (nch, phiN)
    blocks = []
    for i0 in range(0, nch, CHI_BLOCK):
        tl = keep[i0:i0 + CHI_BLOCK]
        CHIb = np.ones((len(tl), len(a)), np.complex128)
        for i, p in enumerate(primes):
            jp = np.array([t[i] for t in tl])
            CHIb *= tabs[i][jp][:, (a % p) - 1]
        blocks.append((slice(i0, i0 + len(tl)), CHIb))
    return a, blocks, ('crt', primes, keep, tabs), nch, phiN


def chi_of_n(ns, meta, nch):
    """按块给出 chi_j(n)：生成器 (slice, CHIn(nb, len(ns)))，ns 均与 N 互素。"""
    kind, primes, keep, tables = meta
    ns = np.asarray(ns, dtype=np.int64)
    for i0 in range(0, nch, CHI_BLOCK):
        tl = keep[i0:i0 + CHI_BLOCK]
        if kind == 'logt':
            logt, p = tables
            j = np.array([t[0] for t in tl])[:, None]
            CHIn = np.exp(2j * np.pi * j * logt[ns % p][None, :] / (p - 1))
        else:
            tabs = tables
            CHIn = np.ones((len(tl), len(ns)), np.complex128)
            for i, p in enumerate(primes):
                jp = np.array([t[i] for t in tl])
                CHIn *= tabs[i][jp][:, (ns % p) - 1]
        yield slice(i0, i0 + len(tl)), CHIn


# ---------------------------------------------------------------- 路径 B: J_chi
def J_chi_2p(N, ts, hs, sigmas, wq, tblock=TBLOCK_2P):
    """N=2p：群 FFT 算本原 (L'/L) + 显式 Euler 因子 e_chi(1/2+s)。流式累加 J_chi。
    wq：积分权重（Simpson），已含 dt。"""
    p = N // 2
    nch = (p - 1) // 2
    J = np.zeros(nch, np.complex128)
    for c, hl in zip(sigmas, hs):
        f = np.conj(hl) / (1 + c + 1j * ts) * wq
        for i0 in range(0, len(ts), tblock):
            sb = c + 1j * ts[i0:i0 + tblock]
            g = NF.g_paper_2p_fft(p, sb, chunk=16)      # (nblk, nch)
            J += f[i0:i0 + len(sb)] @ g
    return J, nch


def J_chi_general(N, a_res, chi_blocks, nch, ts, hs, sigmas, wq, tblock=TBLOCK):
    """一般 N：模 N Hurwitz（自动含全部非本原修正），按 (t 块, chi 块) 流式。
    wq：积分权重（Simpson），已含 dt。"""
    shifts = a_res / float(N)
    lN = math.log(float(N))
    J = np.zeros(nch, np.complex128)
    for c, hl in zip(sigmas, hs):
        f = np.conj(hl) / (1 + c + 1j * ts) * wq
        for i0 in range(0, len(ts), tblock):
            uc = 0.5 + c + 1j * ts[i0:i0 + tblock]
            Z, Zd = NC.hurwitz_z_zd(uc, shifts, chunk=tblock)   # (na, nblk)
            for sl, CHIb in chi_blocks:
                S = CHIb @ Z
                Sd = CHIb @ Zd
                g = (Sd / S - lN).T                              # (nblk, nb)
                J[sl] += f[i0:i0 + len(uc)] @ g
    return J


# ---------------------------------------------------------------- Toeplitz 二次型
def toeplitz_quad(Q, ts, dt, hs, sigmas, wq, X1a=None, X1b=None):
    """sum_{c,d} int int Q(c+d+i(t-u)) a_c(t) b_d(u) dt du，用 FFT 互相关。
    wq：Simpson 权重（已含 dt），a/b 各自乘 wq，故不再另乘 dt^2。
    Q(v) 为可调用对象，返回 Q(c+d+i*v)（v 数组）。
    """
    nt = len(ts)
    L = 1
    while L < 2 * nt - 1:
        L *= 2
    total = 0.0 + 0.0j
    kgrid = np.arange(-(nt - 1), nt) * dt            # v = (i-j) dt
    for ic, c in enumerate(sigmas):
        ac = np.conj(hs[ic]) / (1 + c + 1j * ts) * wq
        if X1a is not None:
            ac = ac * X1a(c + 1j * ts)
        for id_, d in enumerate(sigmas):
            bd = hs[id_] / (1 + d - 1j * ts) * wq
            if X1b is not None:
                bd = bd * X1b(d - 1j * ts)
            conv = np.fft.ifft(np.fft.fft(ac, L) * np.fft.fft(bd[::-1], L))
            # conv[m] = sum_i ac_i * bd[::-1][m-i] = sum_i ac_i bd[nt-1-m+i]
            # 要 corr[k] = sum_j ac_{j+k} bd_j，取 i=j+k => m = nt-1+k
            corr = np.empty(2 * nt - 1, np.complex128)
            for jj, k in enumerate(range(-(nt - 1), nt)):
                corr[jj] = conv[nt - 1 + k]
            Qv = Q(c + d + 1j * kgrid)
            total += np.sum(Qv * corr)
    return total


def X1(s):
    """X_1(s) = Gamma((3/2-s)/2)/Gamma((3/2+s)/2)，用 loggamma 稳定计算。"""
    return np.exp(loggamma((1.5 - s) / 2.0) - loggamma((1.5 + s) / 2.0))


def logPN_vec(w_arr, N, X=3.0e5, npts=2000):
    """log P_N(w) 的批量版（与 ll_core.log_P_N 同公式，但对 w 数组一次算完）。
    P_N(w)=prod_{p>2,p∤N}(1+p^{-w}/(p-2))，尾部用 Euler-Maclaurin 积分补齐。
    """
    w = np.asarray(w_arr, np.complex128)
    P = LC._PR_XP_o; LP = LC._LPR
    mask = (N % P) != 0
    P = P[mask]; LP = LP[mask]
    tot = np.zeros(w.shape, np.complex128)
    for i0 in range(0, len(P), 1000):
        pp = P[i0:i0 + 1000].astype(float)[:, None]
        pw = np.exp(-LP[i0:i0 + 1000][:, None] * w[None, :])
        tot += np.log1p(pw / (pp - 2.0)).sum(axis=0)

    def tail(ww):
        c = ww.real
        V = 40.0 / np.maximum(c, 1e-6)
        v = np.linspace(0.0, 1.0, npts)[:, None] * V[None, :]
        f = np.exp(-ww[None, :] * v) / (math.log(X) + v)
        return X ** (-ww) * np.trapezoid(f, v, axis=0)
    return tot + tail(w) - 0.5 * tail(2 * w)


# 路径 B 的 <D> 用 Gamma_N 直接数值积分（Simpson 权重，H_num_all），与路径 A 的解析阶跃公式
# 是两条独立表示。曾用 ll_core.D_N_grid(w,N) 做 Toeplitz 双积分，但 m=1 项的 mpmath 逐点
# 调用在 nt=2401 时约 7 分钟/case，故改为直接积分（数值一致性见 report.md 的 dt/T 扫描）。


# ---------------------------------------------------------------- 主计算
def run_case(N, Xi, grid, core_only=False, verbose=True):
    t0 = time.time()
    alpha = 1.0 / math.log(N)
    sigmas = (alpha, BETA)
    T, dt = grid['T'], grid['dt']
    ts = np.arange(-T, T + dt / 2, dt)
    nt = len(ts)
    # 积分权重：trapezoid（等权 dt）。曾用复合 Simpson，但 g_chi 在 Re s≈0.1 距零点线
    # 仅 0.1、峰宽 ~0.1，dt=0.05 下 Simpson 的 4/2 交替权重会放大欠采样尖峰误差
    # （实测 dP_rel 反而由 1e-7/3e-6 恶化到 1.9e-4/1.8e-4），故回退等权。
    wq = np.full(nt, dt)
    eXi = math.exp(Xi)
    nmax = int(math.floor(eXi)) + 1

    hs = build_h(Xi, ts, sigmas)
    Lam = lambda_table(nmax)
    ns_all = np.arange(2, nmax + 1)
    lam_all = Lam[2:nmax + 1]
    nz = lam_all > 0
    ns_nz = ns_all[nz]
    lam_nz = lam_all[nz]
    coprime = np.gcd(ns_nz, N) == 1
    ns_cp = ns_nz[coprime]
    lam_cp = lam_nz[coprime]

    H_all = step_H(ns_nz, Xi, sigmas)          # 阶跃公式（含偶数 n，供自检/χ 模型）
    H_cp = H_all[coprime]

    # --- 路径 A ---
    D_A = float(np.sum(lam_cp ** 2 / ns_cp * np.abs(H_cp) ** 2))
    coeff = lam_cp / np.sqrt(ns_cp.astype(float)) * H_cp
    # 模型 A_chi 与真 J_chi 用同一组 χ（同一顺序），保证二次型可比
    a_res, chi_blocks, meta, nch, phiN = chi_setup(N)
    A_chi = np.zeros(nch, np.complex128)
    for sl, CHIn in chi_of_n(ns_cp, meta, nch):
        A_chi[sl] = -(CHIn @ coeff)
    P_A = float(2.0 / phiN * np.sum(np.abs(A_chi) ** 2))
    K_A = 0.0
    T_A = P_A - D_A - K_A

    # --- 路径 B: 真 g_chi ---
    if N == 22054:
        J, nch_b = J_chi_2p(N, ts, hs, sigmas, wq)
    else:
        J = J_chi_general(N, a_res, chi_blocks, nch, ts, hs, sigmas, wq)
        nch_b = nch
    assert nch_b == nch
    P_B = float(2.0 / phiN * np.sum(np.abs(J) ** 2))

    out = dict(N=N, Xi=Xi, eXi=eXi, nmax=nmax, alpha=alpha, beta=BETA,
               T=T, dt=dt, nt=nt, nch=nch, phiN=phiN,
               P_A=P_A, D_A=D_A, K_A=K_A, T_A=T_A, P_B=P_B,
               dP_rel=abs(P_A - P_B) / P_A if P_A else None,
               P_model_eq_D=abs(P_A - D_A) / D_A if D_A else None,
               secs=time.time() - t0)

    if not core_only:
        tk = time.time()
        # 路径 B 的 <D>：Gamma_N 直接数值积分（Simpson），与路径 A 的阶跃公式独立
        Hn = H_num_all(ns_nz, hs, ts, sigmas, wq)
        D_B = float(np.sum(lam_cp ** 2 / ns_cp * np.abs(Hn[coprime]) ** 2))
        # 路径 B 的 <K>：(2.12) 显式核 Toeplitz + FFT 卷积；Q(w) 只依赖 w=c+d+iv，按 c+d 缓存
        cacheK = {}
        SN = LC.S_ser(N)
        def QK(w):
            key = round(float(np.real(w[0])), 9)
            if key not in cacheK:
                if verbose: print(f"    [QK] c+d={key} ...", flush=True)
                w0 = np.asarray(w, np.complex128)
                PNv = np.exp(logPN_vec(w0, N))
                zz = np.array([LC.zeta_c(complex(1 - z)) for z in w0.ravel()]).reshape(w0.shape)
                cacheK[key] = SN * (math.pi / N) ** w0 * PNv * zz
            return cacheK[key]
        K_B = complex(toeplitz_quad(QK, ts, dt, hs, sigmas, wq, X1a=X1, X1b=X1)).real
        T_B = P_B - D_B - K_B
        out.update(D_B=D_B, K_B=K_B, T_B=T_B,
                   dD_rel=abs(D_A - D_B) / D_A if D_A else None,
                   K_abs=abs(K_B), K_rel_P=abs(K_B) / P_B if P_B else None,
                   T_A_vs_B=abs(T_A - T_B), kernel_secs=time.time() - tk)
        out['secs'] = time.time() - t0

    if verbose:
        print(f"  N={N} Xi={Xi:.4f} (e^Xi={eXi:.1f}) T={T} dt={dt} nt={nt}: "
              f"P_A={P_A:.9f} P_B={P_B:.9f} D_A={D_A:.9f} "
              f"dP_rel={out['dP_rel']:.3e} P/D-1={out['P_model_eq_D']:.3e} "
              + (f"D_B={D_B:.9f} K_B={K_B:.3e} " if not core_only else "")
              + f"[{out['secs']:.1f}s]", flush=True)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--core-only', action='store_true')
    ap.add_argument('--case', nargs=2, type=int, default=None, help='N Xi_index(0/1)')
    ap.add_argument('--grid', type=int, default=1, help='index into STAB_GRIDS')
    args = ap.parse_args()

    res = []
    if args.case:
        N = args.case[0]; j = args.case[1]
        Xi = math.log(N / 2.0) - XI_OFFSETS[j]
        r = run_case(N, Xi, STAB_GRIDS[args.grid], core_only=args.core_only)
        res.append(r)
    else:
        for N in (22054, 30030):
            for off in XI_OFFSETS:
                Xi = math.log(N / 2.0) - off
                r = run_case(N, Xi, GRID, core_only=args.core_only)
                r['Xi_offset'] = off
                res.append(r)
    # 稳定性：只对 N=22054、Xi 第一档做 T/dt 扫描（避免 30030 重复昂贵 g_chi）
    if not args.case and not args.core_only:
        N = 22054
        Xi = math.log(N / 2.0) - XI_OFFSETS[0]
        for gi, g in enumerate(STAB_GRIDS):
            if g == GRID:
                continue
            r = run_case(N, Xi, g, core_only=False)
            r['Xi_offset'] = XI_OFFSETS[0]; r['stab_grid_index'] = gi
            res.append(r)

    fname = 'results.json' if not args.case else \
            f"results_case_{args.case[0]}_{args.case[1]}_g{args.grid}.json"
    outpath = os.path.join(ROOT, 'sprint', 'A', fname)
    json.dump(res, open(outpath, 'w'), indent=1, ensure_ascii=False)
    print(f"WROTE {outpath} ({len(res)} cases)", flush=True)
    for r in res:
        print(f"  N={r['N']} off={r.get('Xi_offset')} T={r['T']} dt={r['dt']} "
              f"dP={r['dP_rel']:.3e} " + (f"dD={r.get('dD_rel')} K={r.get('K_B')}" if 'K_B' in r else ""), flush=True)


if __name__ == '__main__':
    main()
