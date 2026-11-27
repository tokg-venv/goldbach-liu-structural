#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
sprint/D/proxy.py — (R) 的「纯有限算术和 + 低维 Rayleigh–Ritz」判据。

目标：不依赖矩阵离散化、不依赖 L 函数、不依赖 φ(N) 特征表，构造 ‖T_N‖ 的合法下界，
      推到尽可能大的 X，判定 c_N=‖T_N‖/δ_N 是「有界常数」还是「缓慢增长」。

核心恒等式（Hexagon (3)，已在项目内核到机器精度，GRH(N) 下）：
    ⟨T_N v_g, v_f⟩ = -B_N(b)/N,
    B_N(b) = Σ_{1≤m<N,(m,N)=1} Λ(m) b(m) [Λ(N-m) - Λ(N+m)],
    f(u)=b(Nu), g∈C_c^∞(4/5,6/5), g≡1 on [9/10,11/10],
    supp b ⊂ (0, N/10)  —— 这是 (3) 的硬约束（约定 2.1），即 z_eff := N/M ≥ 10。

K 维基 {v_g, v_{φ_1},...,v_{φ_K}}，φ_k 支撑于 [M/2, M]（M = N/z_eff）：
  M 矩阵（交叉块，有限和，精确）: ⟨T v_g, v_{φ_k}⟩ = -B_N(φ_k)/N = -u_k/N
  M 矩阵（f-f 块）            : ⟨T v_{φ_k}, v_{φ_l}⟩ = 0（带限坍缩 §3 + 极化）
  G 矩阵                      : diag(‖v_g‖², Q_kl)，G_{g,f}=0（τ-支撑分离，精确）
  Q_kl = ⟨v_{φ_k}, v_{φ_l}⟩   : Hexagon 范数公式 (2) 的一维 GL 求积

把 (g,g) 对角元 a=⟨T v_g,v_g⟩ 置零（见报告 §校准：a≈-1.06<0，置零给出的是
Cauchy–Schwarz 组合下界，它 ≥ 真实 Ritz 值，但仍是 ‖T_N‖ 的合法下界）：
    λ_max(G^{-1/2} M G^{-1/2}) = √(uᵀ Q^{-1} u) / (N ‖v_g‖)      [K 维]
    K=2（单 bump b=φ_1）        = |B_N(b)| / (N ‖v_f‖ ‖v_g‖)      [任务第 2 步目标]

合法性：λ ≤ ‖T_N‖ 恒成立（Cauchy–Schwarz |⟨Tv_g,v_f⟩| ≤ ‖T‖‖v_g‖‖v_f‖）。
故 λ/δ_N > 1 ⇒ (R) 直接证伪（有限精确和、独立）；λ/δ_N 本身是 c_N 的下界。

⚠ 有效域：z_eff ≥ 10。任务给的 z∈[2,4]（M=X/z）使 M≫N/10，此时 g(1±m/N)=0，
   (3) 失效，B_N 只剩诊断意义（identity_valid=0 的行不构成 ‖T_N‖ 下界）。

用法：
  ./.venv/bin/python sprint/D/proxy.py selftest      # δ_N 校验 + B_N 机器精度核对 + 范数一致性
  ./.venv/bin/python sprint/D/proxy.py calibrate     # 小 N 校准（写 calibration.json）
  ./.venv/bin/python sprint/D/proxy.py scan --X 10000 100000 1000000 10000000   # 大 X 扫描（写 proxy.csv）
  ./.venv/bin/python sprint/D/proxy.py scan --X 100000000 --nsmall 4            # 10^8 少量点（分段筛）
"""
import os, sys, math, json, csv, time, argparse
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423
BETA = 0.125
DELTA_30030 = 0.4323102395875476   # 论文附录 B / COMMON.md 校验值

# ---------------------------------------------------------------- 基础工具
def prime_factors(n):
    """n 的不同素因子（升序列）。"""
    n = int(n); out = []; d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out

def sigma_ser(N):
    """奇异级数 S(N)=2C₂∏_{p|N,p>2}(p-1)/(p-2)。"""
    out = 1.0
    for p in prime_factors(N):
        if p > 2:
            out *= (p - 1) / (p - 2)
    return 2.0 * C2 * out

def delta_N(N, SN=None):
    """δ_N = √(S(N)/N) (log N)^{3/2}."""
    if SN is None:
        SN = sigma_ser(N)
    return math.sqrt(SN / N) * math.log(N) ** 1.5

def alpha_N(N):
    return 1.0 / math.log(N)

# ---------------------------------------------------------------- Λ 位筛
def full_sieve(nmax):
    """全筛到 nmax：返回 (Λ 数组 float64, 全部素数 int64)。
       Λ(n)=log p 若 n=p^k (k≥1)，否则 0。素数幂不重叠，逐个覆盖即可。"""
    sieve = np.ones(nmax + 1, dtype=bool)
    sieve[:2] = False
    lim = math.isqrt(nmax)
    for p in range(2, lim + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    primes = np.nonzero(sieve)[0].astype(np.int64)
    lam = np.zeros(nmax + 1, dtype=np.float64)
    for p in primes:
        pk = int(p); lp = math.log(float(p))
        while pk <= nmax:
            lam[pk] = lp
            pk *= p
    return lam, primes

def segment_lam(a, b, base_primes):
    """分段筛：返回 Λ(n) for n∈[a,b]（float64 数组，索引偏移 a）。
       用 base_primes（≤√b 的素数）标记合数，并填入素数幂的 Λ。"""
    n = b - a + 1
    is_prime = np.ones(n, dtype=bool)
    if a <= 1:
        is_prime[0:max(0, 2 - a)] = False          # n=1（及 n=0）不是素数
    lam = np.zeros(n, dtype=np.float64)
    for p in base_primes:
        p = int(p)
        if p * p > b:
            break
        start = max(p * p, ((a + p - 1) // p) * p)
        if start <= b:
            is_prime[start - a::p] = False
        pk = p
        while pk <= b:                            # 素数幂 p^k（含 k=1，稍后被素数循环覆盖为 log p）
            if pk >= a:
                lam[pk - a] = math.log(float(p))
            pk *= p
    # 段内素数：Λ=log n（覆盖上面 k=1 的同一值，等价）
    idx = np.nonzero(is_prime)[0]
    for i in idx:
        nn = a + int(i)
        if nn >= 2:
            lam[i] = math.log(float(nn))
    return lam

# ---------------------------------------------------------------- g profile 与其范数
def g_smooth(u):
    """g∈C_c(4/5,6/5), g≡1 on [9/10,11/10]；过渡用五次 smootherstep S(x)=6x⁵-15x⁴+10x³。"""
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    m1 = (u > 0.8) & (u < 0.9)
    x = (u[m1] - 0.8) / 0.1
    out[m1] = 6 * x**5 - 15 * x**4 + 10 * x**3
    m2 = (u >= 0.9) & (u <= 1.1)
    out[m2] = 1.0
    m3 = (u > 1.1) & (u < 1.2)
    x = (1.2 - u[m3]) / 0.1
    out[m3] = 6 * x**5 - 15 * x**4 + 10 * x**3
    return out

def g_smooth_d(u):
    """g'(u)；S'(x)=30x²(1-x)²，链式 /0.1。"""
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    m1 = (u > 0.8) & (u < 0.9)
    x = (u[m1] - 0.8) / 0.1
    out[m1] = 30 * x**2 * (1 - x)**2 / 0.1
    m3 = (u > 1.1) & (u < 1.2)
    x = (1.2 - u[m3]) / 0.1
    out[m3] = -30 * x**2 * (1 - x)**2 / 0.1
    return out

_GL_CACHE = {}
def gl_nodes(ngl):
    """缓存 Gauss–Legendre 节点（leggauss 每次约 24ms，是主要固定开销）。"""
    if ngl not in _GL_CACHE:
        _GL_CACHE[ngl] = np.polynomial.legendre.leggauss(ngl)
    return _GL_CACHE[ngl]

def g_exp(u):
    """敏感性对照：certify/riesz_f.py GFun 的 C^∞ exp 台阶（g≡1 on [0.9,1.1]）。"""
    u = np.asarray(u, float); out = np.zeros_like(u)
    def step(x):
        x = np.clip(x, 0.0, 1.0); o = np.zeros_like(x)
        nz = (x > 0) & (x < 1)
        o[nz] = np.exp(-1.0 / (x[nz] * (1 - x[nz]))) / math.exp(-4.0)
        return o
    m1 = (u > 0.8) & (u < 0.9); out[m1] = step((u[m1] - 0.8) / 0.1)
    m2 = (u >= 0.9) & (u <= 1.1); out[m2] = 1.0
    m3 = (u > 1.1) & (u < 1.2); out[m3] = 1.0 - step((u[m3] - 1.1) / 0.1)
    return out

def g_exp_d(u):
    u = np.asarray(u, float); out = np.zeros_like(u)
    def stepd(x):
        x = np.clip(x, 0.0, 1.0); o = np.zeros_like(x)
        nz = (x > 0) & (x < 1)
        o[nz] = np.exp(-1.0 / (x[nz] * (1 - x[nz]))) * (1 - 2 * x[nz]) / (x[nz]**2 * (1 - x[nz])**2) / math.exp(-4.0)
        return o
    m1 = (u > 0.8) & (u < 0.9); out[m1] = stepd((u[m1] - 0.8) / 0.1) / 0.1
    m3 = (u > 1.1) & (u < 1.2); out[m3] = -stepd((u[m3] - 1.1) / 0.1) / 0.1
    return out

def norm_vg2(N, alpha, beta=BETA, ngl=600, gfun=None, gdfun=None):
    """‖v_g‖² = (1/2π)∫ (Nu)^{2α}|g/2-u g'|²/(1+(Nu)^{-2(β-α)}) du, u∈(0.8,1.2)。"""
    if gfun is None: gfun, gdfun = g_smooth, g_smooth_d
    a, b = 0.8, 1.2
    x, wq = gl_nodes(ngl)
    u = 0.5 * (b - a) * x + 0.5 * (a + b)
    wt = 0.5 * (b - a) * wq
    D = beta - alpha
    Nu = N * u
    psi = gfun(u) / 2.0 - u * gdfun(u)
    pref = np.exp(2 * alpha * np.log(Nu))
    denom = 1.0 + np.exp(-2 * D * np.log(Nu))
    return float(np.sum(wt * pref * psi**2 / denom) / (2 * math.pi))

# ---------------------------------------------------------------- b 基 φ_k 与 Q 矩阵
def phi_and_d(w, Mlo, Mhi, K):
    """φ_k(w)=sin²(πx)·cos((k-1)πx), x=(w-Mlo)/(Mhi-Mlo), k=1..K；
       返回 (phi, dphi_dw)，各 (K, len(w))。端点 C¹ 归零。"""
    w = np.asarray(w, dtype=float)
    L = Mhi - Mlo
    x = (w - Mlo) / L
    s = np.sin(np.pi * x); c = np.cos(np.pi * x)
    s2 = s * s
    kk = np.arange(K, dtype=float)[:, None]
    cs = np.cos(kk * np.pi * x[None, :])
    sn = np.sin(kk * np.pi * x[None, :])
    phi = s2[None, :] * cs                                  # (K,n)
    ds2 = 2 * s * c * np.pi                                # d(sin²)/dx
    dphi_dx = ds2[None, :] * cs - s2[None, :] * (kk * np.pi) * sn
    dphi = dphi_dx / L
    return phi, dphi

def phi_k_and_d(w, Mlo, Mhi, k):
    """单个基函数 φ_k 及其 w-导数（k=0..K-1），返回两个 (n,) 数组，避免 K×M 大矩阵。"""
    w = np.asarray(w, dtype=float)
    L = Mhi - Mlo
    x = (w - Mlo) / L
    s = np.sin(np.pi * x); c = np.cos(np.pi * x)
    s2 = s * s
    cs = np.cos(k * np.pi * x); sn = np.sin(k * np.pi * x)
    ds2 = 2 * s * c * np.pi
    phi = s2 * cs
    dphi = (ds2 * cs - s2 * (k * np.pi) * sn) / L
    return phi, dphi

def Q_matrix(N, Mlo, Mhi, alpha, K, beta=BETA, ngl=400):
    """Q_kl = ⟨v_{φ_k},v_{φ_l}⟩ = (1/2πN)∫ w^{2α} ψ_k ψ_l/(1+w^{-2Δ}) dw, ψ=φ/2-wφ'."""
    x, wq = gl_nodes(ngl)
    w = 0.5 * (Mhi - Mlo) * x + 0.5 * (Mhi + Mlo)
    wt = 0.5 * (Mhi - Mlo) * wq
    phi, dphi = phi_and_d(w, Mlo, Mhi, K)
    psi = phi / 2.0 - w[None, :] * dphi                    # (K,ngl)
    D = beta - alpha
    weight = np.exp(2 * alpha * np.log(w)) / (1.0 + np.exp(-2 * D * np.log(w))) * wt
    return (psi * weight[None, :]) @ psi.T / (2 * math.pi * N)   # (K,K)

# ---------------------------------------------------------------- B_N(φ_k) 有限和
def B_basis(N, Mlo, Mhi, K, lam_or_seg, pf, seg_off=0):
    """u_k = B_N(φ_k) = Σ_{m∈[Mlo,Mhi],(m,N)=1} Λ(m) φ_k(m) [Λ(N-m)-Λ(N+m)]。
       lam_or_seg: 全筛时全局 lam 数组；分段筛时 (lam_lo, a_lo, lam_hi, a_hi) 两段。
       逐 k 计算以控制峰值内存（不物化 K×M 矩阵）。"""
    m = np.arange(Mlo, Mhi + 1, dtype=np.int64)
    valid = np.ones(len(m), dtype=bool)
    for p in pf:
        valid &= (m % p) != 0
    if isinstance(lam_or_seg, tuple):
        lam_lo, a_lo, lam_hi, a_hi = lam_or_seg
        lm = lam_lo[m - a_lo]
        lminus = lam_hi[(N - m) - a_hi]
        lplus = lam_hi[(N + m) - a_hi]
    else:
        lam = lam_or_seg
        lm = lam[m]
        lminus = lam[N - m]
        lplus = lam[N + m]
    base = lm * (lminus - lplus) * valid                  # (Mlen,) float64
    u = np.empty(K, dtype=float)
    mf = m.astype(float)
    for k in range(K):
        phi_k, _ = phi_k_and_d(mf, Mlo, Mhi, k)
        u[k] = float(np.dot(phi_k, base))
    return u

# ---------------------------------------------------------------- proxy λ
def proxy_for_N(N, z_eff, K, lam_or_seg, gnorm2, identity_valid=True, beta=BETA):
    """返回 dict：K=2 与 K=K(≤8) 的 λ 及中间量。M=N/z_eff，b 支撑 [M/2,M]。"""
    M = int(N / z_eff)
    Mlo, Mhi = max(1, M // 2), M
    if Mhi < Mlo + 8:
        return None
    alpha = alpha_N(N)
    pf = prime_factors(N)
    # 一次算出 K 维基的 u 与 Q；K=2 单 bump 即 k=0 分量
    u = B_basis(N, Mlo, Mhi, K, lam_or_seg, pf)
    Q = Q_matrix(N, Mlo, Mhi, alpha, K)
    B_k2 = float(u[0])
    nf_k2 = math.sqrt(Q[0, 0])
    lam_k2 = abs(B_k2) / (N * nf_k2 * math.sqrt(gnorm2))
    # K 维 Rayleigh–Ritz
    reg = 1e-12 * np.trace(Q) / K
    try:
        x = np.linalg.solve(Q + reg * np.eye(K), u)
        val = float(u @ x)
        lam_k = math.sqrt(max(val, 0.0)) / (N * math.sqrt(gnorm2))
    except np.linalg.LinAlgError:
        lam_k = float('nan')
    SN = sigma_ser(N)
    dlt = delta_N(N, SN)
    return dict(N=N, z_eff=z_eff, M=M, M_over_N=M / N, K=K,
                identity_valid=int(bool(identity_valid)),
                B_k2=B_k2, norm_vf_k2=nf_k2, norm_vg=math.sqrt(gnorm2),
                lambda_k2=lam_k2, lambda_k=lam_k, delta=dlt,
                ratio_k2=lam_k2 / dlt, ratio_k=lam_k / dlt,
                S=SN, alpha=alpha, n_prime_factors=len(pf))

# ---------------------------------------------------------------- 自检
def selftest():
    ok = True
    print("== sprint/D selftest ==")
    # 1. δ_N 口径
    d = delta_N(30030)
    e = abs(d - DELTA_30030)
    print("  [1] δ_N(30030)=%.16f  |Δ|=%.2e" % (d, e))
    ok &= e < 1e-13
    # 2. σ 与 ll_core 交叉核对
    sys.path.insert(0, ROOT)
    import ll_core as L
    e2 = max(abs(sigma_ser(N) - L.S_ser(N)) for N in [2986, 30030, 60060, 510510])
    print("  [2] σ(N) vs ll_core.S_ser max|Δ|=%.2e" % e2)
    ok &= e2 < 1e-13
    # 3. Λ 筛正确性
    lam, primes = full_sieve(60)
    chk = {"Λ(8)=ln2": (lam[8], math.log(2)), "Λ(9)=ln3": (lam[9], math.log(3)),
           "Λ(6)=0": (lam[6], 0.0), "Λ(12)=0": (lam[12], 0.0), "Λ(49)=ln7": (lam[49], math.log(7))}
    e3 = max(abs(a - b) for a, b in chk.values())
    print("  [3] Λ 筛 max|Δ|=%.2e  (#primes≤60=%d)" % (e3, len(primes[primes <= 60])))
    ok &= e3 < 1e-13
    # 4. 恒等式 (3) 的 P 部分经特征正交性独立核对（N=194, b 在 [3,10]）
    #    (2/φ)Σ_{48 奇χ} P_χ^f conj(P_χ^g) 应等于 -B_N(b)/N；纯 χ 正交，不用 L 函数。
    N = 194; p = 97
    CHI, js = L.char_table(p)              # (48, 96)：奇特征，CHI[:,a-1]=χ(a)
    lam2, _ = full_sieve(int(1.2 * N) + 5)
    def bump(m):                            # r/rw/a/check.py 的 exp bump on [3,10]
        m = np.asarray(m, float); out = np.zeros_like(m)
        nz = (m > 3.0) & (m < 10.0)
        if np.any(nz):
            xx = (m[nz] - 3.0) / 7.0
            out[nz] = np.exp(4.0 - 1.0 / (xx * (1 - xx)))
        return out
    # P_χ^f
    Pf = np.zeros(len(js), dtype=complex)
    for m in range(1, N // 10 + 1):
        if math.gcd(m, N) != 1:
            continue
        bm = float(bump(np.array([m]))[0])
        if bm == 0.0:
            continue
        Pf += lam2[m] * bm * CHI[:, (m % p) - 1]
    Pf /= math.sqrt(N)
    # P_χ^g（n 可超过 N，到 1.2N）
    Pg = np.zeros(len(js), dtype=complex)
    for n in range(1, int(1.2 * N) + 1):
        if math.gcd(n, N) != 1:
            continue
        gn = float(g_smooth(np.array([n / N]))[0])
        if gn == 0.0:
            continue
        Pg += lam2[n] * gn * CHI[:, (n % p) - 1]
    Pg /= math.sqrt(N)
    Ppart = (2.0 / (p - 1)) * np.sum(Pf * np.conj(Pg))
    # B_N(b) 用本脚本的有限和（同一 Λ 筛）
    B_direct = 0.0
    for m in range(1, N):
        if math.gcd(m, N) != 1:
            continue
        bm = float(bump(np.array([m]))[0])
        if bm == 0.0:
            continue
        B_direct += lam2[m] * bm * (lam2[N - m] - lam2[N + m])
    e4 = abs(Ppart.real + B_direct / N)
    print("  [4] P-part=%+.15f  -B_N/N=%+.15f  |P+B/N|=%.3e  B_N=%+.8f"
          % (Ppart.real, -B_direct / N, e4, B_direct))
    ok &= e4 < 1e-11 and abs(Ppart.imag) < 1e-11
    # 5. K=1 时 λ_k2 与 λ_k 一致性（同一单 bump）
    g2 = norm_vg2(2986, alpha_N(2986))
    lam3, _ = full_sieve(int(1.2 * 2986) + 5)
    r1 = proxy_for_N(2986, 20, 1, lam3, g2)
    print("  [5] ‖v_g‖²(N=2986)=%.6f  ‖v_g‖=%.4f  λ_k2=%.6e  λ_k1=%.6e"
          % (g2, math.sqrt(g2), r1['lambda_k2'], r1['lambda_k']))
    ok &= abs(r1['lambda_k2'] - r1['lambda_k']) < 1e-12
    print("== " + ("ALL PASS" if ok else "SOME FAILED") + " ==")
    return ok

# ---------------------------------------------------------------- 校准
# 已验证基线 ‖T_N‖（s/b/summary.json，α=1/log N, T=10, dt=0.1；两条独立管线核过）
BASE_NORMT = {2986: 0.6210344102498262, 4006: 0.5537733881197582,
              10006: 0.37163869497130936, 14002: 0.33816125272483627,
              22054: 0.28431454322987926, 30030: 0.348478910911808}

def calibrate(out_json=None):
    """小 N 校准：λ(纯有限和 proxy) 与真实 ‖T_N‖ 之比 r；含真实全算子 Ritz 对照（可选）。"""
    out_json = out_json or os.path.join(HERE, "calibration.json")
    print("== calibrate ==")
    rows = []
    for N in sorted(BASE_NORMT):
        t0 = time.time()
        g2 = norm_vg2(N, alpha_N(N))
        # 位筛到 1.2N+5（z_eff=20 时 N+M ≤ 1.05N；留余量）
        lam, _ = full_sieve(int(1.2 * N) + 5)
        r = proxy_for_N(N, 20, 8, lam, g2)
        normT = BASE_NORMT[N]
        r_cs = r['lambda_k2'] / normT
        r_cs8 = r['lambda_k'] / normT
        # 真实全算子 Rayleigh–Ritz（含 a=⟨Tv_g,v_g⟩）作对照：仅在论文口径 2p 点上做
        r_rr = _full_operator_ritz(N, r['M'], g2) if N in (2986, 4006) else None
        rows.append(dict(N=N, alpha=r['alpha'], S=r['S'], delta=r['delta'],
                         normT=normT, normT_over_delta=normT / r['delta'],
                         lambda_k2=r['lambda_k2'], lambda_k8=r['lambda_k'],
                         ratio_lambda_k2_over_delta=r['ratio_k2'],
                         r_cs_k2=r_cs, r_cs_k8=r_cs8,
                         r_ritz=r_rr['r_ritz'] if r_rr else None,
                         lambda_ritz=r_rr['lambda_ritz'] if r_rr else None,
                         a_diag=r_rr['a_diag'] if r_rr else None,
                         gnorm2=g2, M=r['M'], time_s=time.time() - t0))
        print("  N=%6d  ‖T‖=%.5f  λ_k2=%.4e  r_k2=%.4e  λ_k8=%.4e  r_k8=%.4e  r_Ritz=%s"
              % (N, normT, r['lambda_k2'], r_cs, r['lambda_k'], r_cs8,
                 ("%.4e" % r_rr['r_ritz']) if r_rr else "n/a"))
    # 稳定性：r_k2 跨 N 的变异系数 + 拟合斜率
    rs = np.array([x['r_cs_k2'] for x in rows])
    rs8 = np.array([x['r_cs_k8'] for x in rows])
    Ns = np.array([x['N'] for x in rows], float)
    slope = float(np.polyfit(np.log(Ns), np.log(np.maximum(rs, 1e-300)), 1)[0])
    slope8 = float(np.polyfit(np.log(Ns), np.log(np.maximum(rs8, 1e-300)), 1)[0])
    summary = dict(n_points=len(rows),
                   r_k2_min=float(rs.min()), r_k2_max=float(rs.max()),
                   r_k2_mean=float(rs.mean()),
                   r_k2_cv=float(rs.std() / rs.mean()),
                   r_k2_loglog_slope=slope,
                   r_k8_min=float(rs8.min()), r_k8_max=float(rs8.max()),
                   r_k8_mean=float(rs8.mean()),
                   r_k8_cv=float(rs8.std() / rs8.mean()),
                   r_k8_loglog_slope=slope8,
                   gate_r_ge_0_8=bool(rs8.min() >= 0.8),
                   gate_stable_k8=bool(rs8.std() / rs8.mean() < 0.15),
                   gate_stable_k2=bool(rs.std() / rs.mean() < 0.15))
    print("  summary: r_k2∈[%.4e, %.4e] mean=%.4e cv=%.3f slope=%.4f"
          % (rs.min(), rs.max(), rs.mean(), rs.std() / rs.mean(), slope))
    print("           r_k8∈[%.4e, %.4e] mean=%.4e cv=%.3f slope=%.4f  gate(r≥0.8)=%s stable_k8=%s"
          % (rs8.min(), rs8.max(), rs8.mean(), rs8.std() / rs8.mean(), slope8,
             summary['gate_r_ge_0_8'], summary['gate_stable_k8']))
    json.dump(dict(rows=rows, summary=summary,
                   note="normT 基线来自 s/b/summary.json（已验证）；r_Ritz 为全算子 Rayleigh–Ritz 对照（含 (g,g) 对角元 a<0）"),
              open(out_json, "w"), indent=1, ensure_ascii=False)
    print("  -> " + out_json)
    return rows, summary

def _full_operator_ritz(N, M, gnorm2):
    """可选对照：用 s/b 修正后「论文口径」算子 sb_core.build_M（含非本原 Euler 因子，
       单减 p=2）算 2 维基 {v_g,v_f} 的真实 Rayleigh–Ritz 值，并给出 (g,g) 对角元
       a=⟨Tv_g,v_g⟩（量化「置零对角块」的影响）。‖T‖=max|eig(M)|（与 s/b 基线一致）。
       注意：网格 T=10 只覆盖 v_g 的 |t|≤10 部分，v_g 的 L² 尾质量有大截断，
       故此对照是「指示性」的，不是 v_g 未截断范数（见报告 §校准）。"""
    try:
        sys.path[:0] = [os.path.join(ROOT, "s", "b"), os.path.join(ROOT, "r", "n"),
                        os.path.join(ROOT, "atk", "c"), os.path.join(ROOT, "routeb"),
                        os.path.join(ROOT, "certify")]
        import sb_core as SB
        import riesz_f as RF
        alpha, beta = alpha_N(N), BETA
        d = SB.build_M(N, T=10.0, dt=0.1, gmode="fft", pipeline="A")
        Mx, s, dt = d['M'], d['s'], d['dt']
        ev = np.linalg.eigvalsh(Mx)
        normT = float(max(abs(ev.min()), abs(ev.max())))
        # v_g：GFun（g≡1 on [0.9,1.1]）；v_f：sin² bump on [M/2,M]
        vg = RF.v_fun(RF.GFun(), s, N, alpha, beta, ngl=400)
        class Bump:
            def __init__(self, lo, hi): self.lo, self.hi = lo, hi
            def f(self, u):
                w = N * np.asarray(u, float); x = (w - self.lo) / (self.hi - self.lo)
                out = np.zeros_like(x); nz = (x > 0) & (x < 1)
                out[nz] = np.sin(np.pi * x[nz])**2
                return out
            def fd(self, u):
                w = N * np.asarray(u, float); L = self.hi - self.lo
                x = (w - self.lo) / L
                out = np.zeros_like(x); nz = (x > 0) & (x < 1)
                out[nz] = np.pi / L * np.sin(2 * np.pi * x[nz])
                return N * out
            def V(self, u):
                u = np.asarray(u, float)
                return np.sqrt(u) * (self.f(u) / 2.0 - u * self.fd(u))
            def supp_u(self): return self.lo / N, self.hi / N
            def supp_tau(self, NN=None):
                lo, hi = self.supp_u(); return -math.log(N * hi), -math.log(N * lo)
        vf = RF.v_fun(Bump(M // 2, M), s, N, alpha, beta, ngl=400)
        V2 = np.column_stack([vg, vf])
        Mq = dt * (V2.conj().T @ (Mx @ V2))       # ⟨Tv_j,v_i⟩ 离散
        Gq = dt * (V2.conj().T @ V2)              # ⟨v_j,v_i⟩ 离散
        w = np.linalg.eigvals(np.linalg.solve(Gq, Mq))
        lam = float(np.max(np.abs(w.real)))
        return dict(r_ritz=lam / normT, lambda_ritz=lam, a_diag=float(Mq[0, 0].real),
                    normT=normT, Mff=float(Mq[1, 1].real), Mgf=float(Mq[0, 1].real),
                    Ggg=float(Gq[0, 0].real), Gff=float(Gq[1, 1].real),
                    Ggf=float(Gq[0, 1].real),
                    note="T=10 网格；v_g 尾质量被截断，Ggg 远小于未截断 ‖v_g‖²")
    except Exception as ex:
        print("    [warn] full-operator Ritz 跳过: %r" % (ex,))
        return None

# ---------------------------------------------------------------- N 生成（三类）
def smooth_even_numbers(X, lo, hi, cap=400):
    """生成形如 2^a 3^b 5^c 7^d 11^e 13^f 的偶数，落在 [lo,hi]。"""
    ps = [2, 3, 5, 7, 11, 13, 17]
    out = []
    def rec(i, v):
        if len(out) >= cap: return
        if i == len(ps):
            if lo <= v <= hi and v % 2 == 0: out.append(v)
            return
        p = ps[i]; vv = v
        while vv <= hi:
            rec(i + 1, vv)
            vv *= p
            if vv > hi: break
    rec(0, 1)
    return out

def is_prime(n):
    """确定性 Miller–Rabin（对 n<2^64 用这组基足够）。"""
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def has_square_factor(v, pf=None):
    if pf is None: pf = prime_factors(v)
    for p in pf:
        n = v; e = 0
        while n % p == 0: n //= p; e += 1
        if e >= 2: return True
    return False

def gen_Ns_big(X, n_per=4, seed=7):
    """10^8 量级：不依赖 X 量级素数表，用 Miller–Rabin 找 2p，smooth 数给另两类。"""
    rng = np.random.default_rng(seed + int(X) // 1000)
    out = []
    tries = 0
    while sum(1 for _, k in out if k == "2p") < n_per and tries < 200000:
        tries += 1
        c = int(rng.integers(max(3, X // 4), X // 2)) | 1
        if is_prime(c): out.append((2 * c, "2p"))
    sm = sorted(set(smooth_even_numbers(X, X // 2, X, cap=8000)))
    hc = [v for v in sm if len(prime_factors(v)) >= 5]
    sf = [v for v in sm if has_square_factor(v)]
    for tag, arr in (("highly_composite", hc), ("small_prime_factors", sf)):
        if arr:
            idx = np.linspace(0, len(arr) - 1, min(n_per, len(arr)), dtype=int)
            out += [(arr[i], tag) for i in idx]
    seen = set(); res = []
    for N, k in out:
        if N not in seen and X // 2 <= N <= X and N % 2 == 0:
            seen.add(N); res.append((N, k))
    return res

def gen_Ns(X, primes, n_per=12, seed=12345):
    """三类各 n_per 个偶数 N∈[X/2, X]（若该类不足则少取）。"""
    rng = np.random.default_rng(seed + int(X))
    lo, hi = X // 2, X
    out = []
    # (1) 2p 型：p 素数∈[X/4, X/2]
    cand = primes[(primes >= max(3, X // 4)) & (primes <= X // 2)]
    cand = cand[cand * 2 <= X]
    if len(cand):
        pick = cand[np.linspace(0, len(cand) - 1, min(n_per, len(cand)), dtype=int)]
        for p in pick:
            out.append((int(2 * p), "2p"))
    # (2) 高合成 / (3) 含小素因子：从 smooth numbers 里按素因子结构分
    sm = smooth_even_numbers(X, lo, hi, cap=6000)
    sm = sorted(set(sm))
    hc, sf = [], []
    for v in sm:
        f = prime_factors(v)
        if len(f) >= 4: hc.append(v)
        # 含平方因子（2^a 或 3^b 等幂次≥2）
        n = v; has_sq = False
        for p in f:
            e = 0
            while n % p == 0: n //= p; e += 1
            if e >= 2: has_sq = True
        if has_sq: sf.append(v)
    if hc:
        pick = [hc[i] for i in np.linspace(0, len(hc) - 1, min(n_per, len(hc)), dtype=int)]
        out += [(v, "highly_composite") for v in pick]
    if sf:
        pick = [sf[i] for i in np.linspace(0, len(sf) - 1, min(n_per, len(sf)), dtype=int)]
        out += [(v, "small_prime_factors") for v in pick]
    # 去重
    seen = set(); res = []
    for N, k in out:
        if N not in seen and lo <= N <= hi and N % 2 == 0:
            seen.add(N); res.append((N, k))
    return res

# ---------------------------------------------------------------- 大 X 扫描
def scan_X(X, z_list, K, lam, primes, n_per=12, tag="full", base_primes=None, Ns=None):
    """扫描单量级：全筛用共享 lam；分段筛（tag='seg'）按 N 现场造两段 Λ。"""
    if Ns is None:
        Ns = gen_Ns(X, primes, n_per=n_per)
    rows = []
    for N, kind in Ns:
        t0 = time.time()
        g2 = norm_vg2(N, alpha_N(N))
        if tag == "full":
            lam_or = lam
        else:
            Mmax = int(N / min(z_list))       # 最大 M（z 最小）
            a_lo, b_lo = 1, Mmax
            a_hi, b_hi = max(1, N - Mmax), N + Mmax
            lam_or = (segment_lam(a_lo, b_lo, base_primes), a_lo,
                      segment_lam(a_hi, b_hi, base_primes), a_hi)
        for z in z_list:
            valid = (N / z <= N / 10 + 1e-9)   # 恒等式 (3) 的硬约束 M≤N/10
            r = proxy_for_N(N, z, K, lam_or, g2, identity_valid=valid)
            if r is None: continue
            r.update(kind=kind, X=X, time_s=time.time() - t0, tag=tag)
            rows.append(r)
    return rows

FIELDS = ["X", "N", "kind", "n_prime_factors", "z_eff", "M", "M_over_N", "K",
          "identity_valid", "S", "alpha", "delta", "B_k2", "norm_vf_k2", "norm_vg",
          "lambda_k2", "lambda_k", "ratio_k2", "ratio_k", "time_s", "tag"]

def scan(Xs, z_main, K, n_per, out_csv=None, out_extra=None):
    out_csv = out_csv or os.path.join(HERE, "proxy.csv")
    out_extra = out_extra or os.path.join(HERE, "scan_summary.json")
    # 诊断 z∈[2,4]（超出 (3) 有效域，仅算术涨落）仅对 X≤1e7 跑
    z_diag = [4, 3, 2]
    all_rows = []
    t_all = time.time()
    for X in Xs:
        t0 = time.time()
        if X <= 10_000_000:
            nmax = int(2 * X)
            lam, primes = full_sieve(nmax)
            z_list = list(z_main) + z_diag
            rows = scan_X(X, z_list, K, lam, primes, n_per=n_per, tag="full")
            mem = (lam.nbytes + 2 * X) / 1e6
        else:
            # 10^8：分段筛，只跑合法 z（省内存），少量点
            base = full_sieve(math.isqrt(int(2.2 * X)) + 10)[1]
            z_list = [z for z in z_main if z >= 10]
            Ns_big = gen_Ns_big(X, n_per=max(4, n_per // 3))
            rows = scan_X(X, z_list, K, None, None, tag="seg",
                          base_primes=base, Ns=Ns_big)
            mem = 0.0
            for (N, kind) in Ns_big:
                Mmax = int(N / min(z_list))
                mem = max(mem, (Mmax + 2 * Mmax + 2) * 8 / 1e6)   # 两段 Λ 的峰值
        for r in rows:
            all_rows.append(r)
        dt = time.time() - t0
        ok = [r for r in rows if r['identity_valid']]
        okk = max(ok, key=lambda r: r['ratio_k']) if ok else None
        print("  X=%-10d  N=%2d  rows=%3d  max λ/δ_N(valid,K)=%.4e @N=%d  t=%.2fs  mem≈%.0fMB"
              % (X, len(set(r['N'] for r in rows)), len(rows),
                 okk['ratio_k'] if okk else float('nan'), okk['N'] if okk else 0, dt, mem))
    # 写 csv
    with open(out_csv, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS, extrasaction="ignore")
        w.writeheader()
        for r in all_rows:
            w.writerow(r)
    # 逐 X 汇总（仅 identity_valid 行）
    summary = []
    for X in Xs:
        rs = [r for r in all_rows if r['X'] == X and r['identity_valid']]
        for z in sorted(set(r['z_eff'] for r in rs)):
            rz = [r for r in rs if r['z_eff'] == z]
            mk = max(rz, key=lambda r: r['ratio_k'])
            m2 = max(rz, key=lambda r: r['ratio_k2'])
            summary.append(dict(X=X, z_eff=z, n=len(rz),
                                max_ratio_k=max(r['ratio_k'] for r in rz),
                                mean_ratio_k=float(np.mean([r['ratio_k'] for r in rz])),
                                max_ratio_k2=max(r['ratio_k2'] for r in rz),
                                mean_ratio_k2=float(np.mean([r['ratio_k2'] for r in rz])),
                                argmaxN_k=mk['N'], argmaxN_k2=m2['N']))
    # 诊断 z∈[2,4] 的纯算术 λ（无效下界）单独汇总
    diag = []
    for X in Xs:
        rs = [r for r in all_rows if r['X'] == X and not r['identity_valid']]
        for z in sorted(set(r['z_eff'] for r in rs)):
            rz = [r for r in rs if r['z_eff'] == z]
            diag.append(dict(X=X, z_eff=z, n=len(rz),
                             max_ratio_k=max(r['ratio_k'] for r in rz),
                             mean_ratio_k=float(np.mean([r['ratio_k'] for r in rz]))))
    # 拟合 γ：每个 X 取「合法 z 的全体行」的 max ratio_k
    xs, ys = [], []
    for X in Xs:
        rz = [r['ratio_k'] for r in all_rows if r['X'] == X and r['identity_valid']]
        if rz:
            xs.append(math.log10(X)); ys.append(math.log10(max(rz)))
    gamma = float(np.polyfit(xs, ys, 1)[0]) if len(xs) >= 2 else None
    fit = dict(X=[10**v for v in xs], max_ratio=[10**v for v in ys], gamma=gamma)
    json.dump(dict(per_X=summary, diagnostic_invalid=diag, gamma_fit=fit,
                   total_rows=len(all_rows), wall_s=time.time() - t_all,
                   z_main=z_main, z_diag=z_diag, K=K),
              open(out_extra, "w"), indent=1, ensure_ascii=False)
    print("  -> %s (%d rows), %s" % (out_csv, len(all_rows), out_extra))
    print("  γ (max λ/δ_N ∝ X^γ, 合法 z) = %s" % ("%.5f" % gamma if gamma is not None else "n/a"))
    return all_rows, summary, gamma

# ---------------------------------------------------------------- 数值稳定性
def stability(out_json=None):
    """COMMON.md 要求的稳定性检查（本判据无 dt/T 离散化，代之以求积/基维/筛/口径检查）。"""
    out_json = out_json or os.path.join(HERE, "stability.json")
    print("== stability ==")
    res = {}
    # (1) GL 求积节点数稳定性（Q 与 ‖v_g‖² 同时变）
    gl_rows = []
    for N in [2986, 10006, 1000000]:
        alpha = alpha_N(N); lam, _ = full_sieve(int(1.2 * N) + 5)
        M = int(N / 20); Mlo, Mhi = M // 2, M
        vals = []
        for ngl in [200, 400, 800, 1600]:
            g2 = norm_vg2(N, alpha, ngl=ngl)
            Q = Q_matrix(N, Mlo, Mhi, alpha, 8, ngl=ngl)
            u = B_basis(N, Mlo, Mhi, 8, lam, prime_factors(N))
            x = np.linalg.solve(Q + 1e-12 * np.trace(Q) / 8 * np.eye(8), u)
            vals.append(math.sqrt(max(u @ x, 0)) / (N * math.sqrt(g2)))
        spread = (max(vals) - min(vals)) / float(np.mean(vals))
        gl_rows.append(dict(N=N, ngl=[200, 400, 800, 1600], lambda_k=vals, rel_spread=spread))
        print("  [GL] N=%7d  λ(ngl=200..1600)=%s  rel_spread=%.2e" % (N, ["%.6e" % v for v in vals], spread))
    res['gl_nodes'] = gl_rows
    # (2) 基维数 K 稳定性（proxy 随 K 单调不减，K≥4 后收敛）
    k_rows = []
    for N in [2986, 100000]:
        alpha = alpha_N(N); lam, _ = full_sieve(int(1.2 * N) + 5)
        g2 = norm_vg2(N, alpha)
        vals = []
        for K in [1, 2, 4, 6, 8, 10]:
            r = proxy_for_N(N, 20, K, lam, g2)
            vals.append(r['lambda_k'])
        k_rows.append(dict(N=N, K=[1, 2, 4, 6, 8, 10], lambda_k=vals,
                           ratio_8_10=vals[4] / vals[5]))
        print("  [ K] N=%7d  λ(K=1..10)=%s" % (N, ["%.5e" % v for v in vals]))
    res['K_dim'] = k_rows
    # (3) g profile 敏感性（‖v_g‖ 是 N-无关常数因子，换 profile 只整体缩放，不改 γ）
    gp = []
    for N in [2986, 100000, 10000000]:
        a = alpha_N(N)
        g1 = norm_vg2(N, a, gfun=g_smooth, gdfun=g_smooth_d)
        g2 = norm_vg2(N, a, gfun=g_exp, gdfun=g_exp_d)
        gp.append(dict(N=N, norm_vg2_smoothstep=g1, norm_vg2_expstep=g2,
                       norm_vg_smooth=math.sqrt(g1), norm_vg_exp=math.sqrt(g2),
                       ratio_exp_over_smooth=math.sqrt(g2 / g1)))
        print("  [ g] N=%9d  ‖v_g‖(quintic)=%.4f  ‖v_g‖(exp C^∞)=%.4f  比=%.4f"
              % (N, math.sqrt(g1), math.sqrt(g2), math.sqrt(g2 / g1)))
    res['g_profile'] = gp
    # (4) 全筛 vs 分段筛一致性
    lam, pr = full_sieve(30000)
    seg = segment_lam(12000, 30000, pr[pr <= math.isqrt(30000) + 1])
    err = float(np.abs(seg - lam[12000:30001]).max())
    print("  [Λ ] full vs segment max|Δ|=%.2e" % err)
    res['sieve_full_vs_segment'] = dict(max_abs_err=err)
    json.dump(res, open(out_json, "w"), indent=1, ensure_ascii=False)
    print("  -> " + out_json)
    return res

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["selftest", "calibrate", "scan", "stability", "all"])
    ap.add_argument("--X", type=int, nargs="*", default=[10_000, 100_000, 1_000_000, 10_000_000])
    ap.add_argument("--z", type=int, nargs="*", default=[20, 10])
    ap.add_argument("--K", type=int, default=8)
    ap.add_argument("--nper", type=int, default=12)
    ap.add_argument("--no-ritz", action="store_true", help="校准时跳过全算子 Ritz 对照")
    args = ap.parse_args()
    if args.mode in ("selftest", "all"):
        selftest()
    if args.mode in ("calibrate", "all"):
        if args.no_ritz:
            global _full_operator_ritz
            _full_operator_ritz = lambda *a, **k: None
        calibrate()
    if args.mode in ("stability", "all"):
        stability()
    if args.mode in ("scan", "all"):
        scan(args.X, args.z, args.K, args.nper)

if __name__ == "__main__":
    main()
