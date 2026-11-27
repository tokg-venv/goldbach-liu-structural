#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
sprint E — 纯显式核检验（只含 zeta / Gamma / Euler 乘积；不含 L-零点、不含 g_chi）

E1 轮廓无关性：在 sigma=1/9,1/4,1/2 三条内线上，对同一个解析检验函数 h
    离散化算显式部分 (D_N+K_N) 的 Hermitian 二次型，比较相对差。
E2 K 消失阈值：核算 (2.11) 尺度展开里三个 Beta 积分的 A 量级，数值测
    <K h,h> 的频率起始点，判定阈值 e^Xi < N/2 还是 N^2/2，核对与 -1.200 的冲突。
E3 w=0 常数对齐：w^2 G_N(w) 极限、S(N)*c0、D_N 与 K_N 的 1/w^2 系数、c 系数、
    (2.11)/(2.12) 归一化、ll_core.P_N 在 w->0 的尾项失真。

用法： ./.venv/bin/python sprint/E/contour.py
输出： sprint/E/contour.json
"""
import os, sys, json, time, math
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))   # sprint/E -> sprint -> root
sys.path.insert(0, ROOT)

import numpy as np
import mpmath as mp
from scipy.special import loggamma
import ll_core as L

mp.mp.dps = 40
C2 = L.C2
XCAP = 3_000_000
_PR = L.primes_upto(XCAP)
_PRo = _PR[_PR > 2]                       # int array, p>2 (for E3 high-precision)
_PRof = _PRo.astype(float)
_LOGP = np.log(_PRof)
# 向量化 logPN_vec 用 3e5 以内素数即可（primezeta 覆盖全部素数的 p^{-1-w} 主项，
# A=sum[log(1+..)-p^{-1-w}] 收敛到 O(p^{-2})，3e5 截断尾 ~1e-8，且内存 <20MB）
XSMALL = 300_000
_P3 = L.primes_upto(XSMALL)
_P3o = _P3[_P3 > 2]
_P3f = _P3o.astype(float)
_LP3 = np.log(_P3f)
_B = L._B                                  # Bernoulli fractions

# ----------------------------------------------------------------------------
# 高精度、向量化解析核工具（复参数 w 也适用）
# ----------------------------------------------------------------------------
def _mu(k):
    n, c, d = k, 0, 2
    while d * d <= n:
        if n % d == 0:
            n //= d; c += 1
            if n % d == 0: return 0
        d += 1
    if n > 1: c += 1
    return -1 if c % 2 else 1


def zeta_vec(s):
    """zeta(s) 的 Euler-Maclaurin 解析延拓（向量化，a=1, N=64, K=20；同 ll_core.hurwitz）。"""
    s = np.asarray(s, dtype=np.complex128)
    tot = np.zeros_like(s)
    for n in range(64):
        tot += (1.0 + n) ** (-s)
    W = 65.0
    tot += W ** (1 - s) / (s - 1) + 0.5 * W ** (-s)
    rs = np.ones_like(s)
    for k in range(1, 21):
        m = 2 * k - 1
        rs = s.copy() if k == 1 else rs * (s + (m - 2)) * (s + (m - 1))
        tot += float(_B[2 * k]) / math.factorial(2 * k) * rs * W ** (-s - 2 * k + 1)
    return tot


def primezeta_vec(s, K=40):
    """prime zeta P(s)=sum_p p^{-s} = sum_k mu(k)/k log zeta(ks)，向量化。"""
    s = np.asarray(s, dtype=np.complex128)
    out = np.zeros_like(s)
    for k in range(1, K + 1):
        mk = _mu(k)
        if mk:
            out += mk / k * np.log(zeta_vec(k * s))
    return out


def prime_factors(N):
    n, out = int(N), []
    for q in L.primes_upto(int(math.isqrt(n)) + 1):
        if n % q == 0:
            while n % q == 0: n //= q
            if q > 2: out.append(int(q))
    if n > 2: out.append(int(n))
    return out


def logPN_vec(w, N):
    """
    log P_N(w)=sum_{p>2,p∤N} log(1+p^{-w}/(p-2)), 高精度向量化。
    拆分 = A(w) + primezeta(1+w) - 2^{-1-w} - sum_{p|N}p^{-1-w},
    A(w)=sum_{p<=X}[log(1+p^{-w}/(p-2))-p^{-1-w}]（O(p^{-2}) 收敛）+ 尾估计。
    """
    w = np.asarray(w, dtype=np.complex128)
    flat = w.ravel()
    Pm = _P3f[(N % _P3o) != 0]
    Lm = _LP3[(N % _P3o) != 0]
    PF = prime_factors(N)
    out = np.empty(flat.shape, dtype=np.complex128)
    for a in range(0, flat.size, 48):
        ww = flat[a:a + 48]
        x = np.exp(-ww[:, None] * Lm[None, :])            # p^{-w}
        A = (np.log1p(x / (Pm[None, :] - 2)) - x / Pm[None, :]).sum(axis=1)
        B = primezeta_vec(1 + ww)
        B -= np.exp(-(1 + ww) * np.log(2.0))
        for q in PF:
            B -= np.exp(-(1 + ww) * np.log(float(q)))
        Atail = 1.5 * np.exp(-(1 + ww) * np.log(XSMALL)) / ((1 + ww) * np.log(XSMALL))
        out[a:a + 48] = A + B + Atail
    return out.reshape(w.shape)


def X1(u):
    """Gamma((3/2-u)/2)/Gamma((3/2+u)/2)，用 loggamma 避免 overflow。"""
    return np.exp(loggamma((1.5 - u) / 2) - loggamma((1.5 + u) / 2))


def G_N(w, N):
    """G_N(w)=(pi/N)^w P_N(w) zeta(1-w)；K_N(s,z)=S(N) G_N(s+z) X1(s)X1(z)。"""
    return np.exp(np.asarray(w) * np.log(math.pi / N)) * np.exp(logPN_vec(w, N)) * zeta_vec(1 - np.asarray(w))


# ----------------------------------------------------------------------------
# Hermitian 二次型的 Toeplitz 快速求值
# ----------------------------------------------------------------------------
def toeplitz_quad(U, V, Tk, brute=False):
    """sum_{i,j} U_i V_j T(t_i-t_j)，Tk[n-1+k]=T(k dt)，用 FFT 循环卷积 O(n log n)。"""
    n = len(U)
    L2 = 1 << int(math.ceil(math.log2(2 * n - 1)))
    kk = np.arange(-(n - 1), n)
    c = np.zeros(L2, dtype=np.complex128)
    c[kk % L2] = Tk
    Up = np.zeros(L2, dtype=np.complex128); Vp = np.zeros(L2, dtype=np.complex128)
    Up[:n] = U; Vp[:n] = V
    d = np.fft.ifft(np.fft.fft(Vp) * np.fft.fft(c))
    val = np.dot(Up, d)
    if brute:
        M = Tk[(np.arange(n)[:, None] - np.arange(n)[None, :]) + (n - 1)]
        v2 = U @ M @ V
        assert abs(val - v2) < 1e-8 * max(1.0, abs(v2)), (val, v2)
    return val


def build_kernel(sigma, dt, T, N, SN):
    """在一条内线 Re s=sigma 上预算所有核数组（核关于 w=s+zbar 是 Toeplitz + 可分离 X1 因子）。"""
    t = np.arange(-T, T + 1e-9, dt)
    n = len(t)
    kk = np.arange(-(n - 1), n)
    r = kk * dt
    w = 2 * sigma + 1j * r                 # s_i+zbar_j = 2sigma + i(t_i-u_j)
    # 分块算 D_N_grid：其内部 _Psi_series 会构造 (len(s) x 2000) 复数数组，
    # 一次性喂 6401 点会 >200MB，违反 COMMON 的 40MB 上限。
    Dk = np.empty(w.shape, dtype=np.complex128)
    for a in range(0, w.size, 256):
        Dk[a:a + 256] = L.D_N_grid(w[a:a + 256], N)
    Gk = G_N(w, N)                        # G_N(w)
    Xs = X1(sigma + 1j * t)               # X1(s_i)
    Xz = X1(sigma - 1j * t)               # X1(zbar_j) = conj(X1(s_j))
    s = sigma + 1j * t
    Nw = np.exp(w * np.log(N))            # 论文式补偿权重 N^{s+zbar}=N^w
    return dict(t=t, n=n, dt=dt, T=T, w=w, Dk=Dk, Gk=Gk, Xs=Xs, Xz=Xz,
                Nw=Nw, s=s, sigma=sigma, N=N, SN=SN)


def Q_DK(B, hvals, comp=False):
    """
    <(D+K) h,h> 在 B 的内线上，核 = [D_N(w)+K_N(s,zbar)] / ((1+s)(1+zbar))。
    hvals = h(s_i)，同一网格 z_j=s_j。
    comp=True 时把核整体乘 N^{s+zbar}（对齐论文 Lemma 7.2 / Prop 7.4 的补偿权重）。
    返回 (Q_D, Q_K, Q_total, norm2)。
    """
    A = np.conj(hvals) / (1 + B['s'])             # conj(h(s))/(1+s)
    Bh = hvals / (1 + np.conj(B['s']))           # h(z)/(1+zbar)
    Dk = B['Dk'] * (B['Nw'] if comp else 1.0)
    Gk = B['Gk'] * (B['Nw'] if comp else 1.0)
    qD = toeplitz_quad(A, Bh, Dk)
    qK = B['SN'] * toeplitz_quad(A * B['Xs'], Bh * B['Xz'], Gk)
    norm2 = float(np.sum(np.abs(hvals) ** 2) * B['dt'])
    return qD, qK, qD + qK, norm2


# ----------------------------------------------------------------------------
# 检验函数 h
# ----------------------------------------------------------------------------
def h_gauss(s, c, xi0):
    """Gaussian psi 的 Fourier-Laplace: h(s)=exp(c s^2 - xi0 s)（整函数，t 方向 Gaussian 衰减）。
       psi(xi) ~ exp(-(xi-xi0)^2/(2 delta^2)), delta^2 = 2c。"""
    return np.exp(c * s * s - xi0 * s)


def h_bump(s, lo, hi, nxi=2400):
    """紧支撑（带限）频谱 psi 的 Fourier-Laplace: h(s)=int psi(xi) e^{-xi s} dxi。
       psi 为 [lo,hi] 上的 C^inf bump。分块避免大矩阵。"""
    xi = np.linspace(lo, hi, nxi)
    x = 2.0 * (xi - lo) / (hi - lo) - 1.0
    with np.errstate(divide='ignore'):
        psi = np.where(np.abs(x) < 1.0, np.exp(-1.0 / (1.0 - x ** 2)), 0.0)
    psi[0] = psi[-1] = 0.0
    wts = np.ones(nxi) * (xi[1] - xi[0]); wts[0] *= 0.5; wts[-1] *= 0.5
    pw = psi * wts
    s = np.asarray(s, dtype=np.complex128)
    out = np.empty(s.shape, dtype=np.complex128)
    flat = s.ravel()
    for a in range(0, flat.size, 128):
        ss = flat[a:a + 128]
        E = np.exp(-ss[:, None] * xi[None, :])
        out.ravel()[a:a + 128] = E @ pw
    return out.reshape(s.shape)


# ----------------------------------------------------------------------------
# E1 轮廓无关性
# ----------------------------------------------------------------------------
def run_E1():
    t0 = time.time()
    N = 2986
    SN = L.S_ser(N)
    sigmas = [1.0 / 9.0, 1.0 / 4.0, 1.0 / 2.0]
    grids = [(10.0, 0.02, 'coarse'), (16.0, 0.01, 'fine')]
    hparams = [(0.5, math.log(N), 'edge_gauss'), (0.5, 3.0, 'low_gauss')]
    settings = [(False, 'plain'), (True, 'Nweight_comp')]
    out = {'N': N, 'S_N': SN, 'sigmas': sigmas, 'cases': [], 'selfcheck': {}}

    # 自检：FFT Toeplitz quad vs 直接矩阵；Hermitian 性
    B0 = build_kernel(1.0 / 9.0, 0.05, 2.0, N, SN)
    hh = h_gauss(B0['s'], 0.5, 3.0)
    qD, qK, qT, nn = Q_DK(B0, hh)
    U = np.conj(hh) / (1 + B0['s']); V = hh / (1 + np.conj(B0['s']))
    try:
        toeplitz_quad(U[:60], V[:60], B0['Dk'][(B0['n'] - 1) - 59:(B0['n'] - 1) + 60], brute=True)
        out['selfcheck']['fft_vs_brute'] = 'PASS'
    except AssertionError as e:
        out['selfcheck']['fft_vs_brute'] = 'FAIL ' + str(e)
    out['selfcheck']['hermitian_imag_over_abs'] = float(abs(qT.imag) / max(1e-30, abs(qT.real)))

    for (T, dt, gname) in grids:
        builds = {sg: build_kernel(sg, dt, T, N, SN) for sg in sigmas}
        for (c, xi0, hname) in hparams:
            for (comp, sname) in settings:
                vals = []
                for sg in sigmas:
                    B = builds[sg]
                    h = h_gauss(B['s'], c, xi0)
                    qD, qK, qT, nn = Q_DK(B, h, comp=comp)
                    vals.append(dict(sigma=sg, Q_D=complex(qD), Q_K=complex(qK),
                                     Q=complex(qT), Q_norm=complex(qT / nn), norm2=nn,
                                     imag=float(qT.imag)))
                qn = [v['Q_norm'] for v in vals]
                qraw = [v['Q'] for v in vals]
                def maxrel(a):
                    m = sum(a) / 3.0
                    return max(abs(x - m) for x in a) / max(1e-30, abs(m))
                rec = dict(grid=gname, T=T, dt=dt, n=builds[1 / 9]['n'],
                           h=hname, c=c, xi0=xi0, setting=sname,
                           compensated=comp, values=vals,
                           max_rel_diff_norm=float(maxrel(qn)),
                           max_rel_diff_raw=float(maxrel(qraw)),
                           pairwise=dict(r12=float(abs(qn[0] - qn[1]) / max(1e-30, abs(qn[1]))),
                                         r13=float(abs(qn[0] - qn[2]) / max(1e-30, abs(qn[2]))),
                                         r23=float(abs(qn[1] - qn[2]) / max(1e-30, abs(qn[2])))))
                rec['PASS'] = bool(rec['max_rel_diff_norm'] < 1e-6)
                out['cases'].append(rec)
    out['elapsed_s'] = time.time() - t0
    return out


# ----------------------------------------------------------------------------
# E2 K 消失阈值
# ----------------------------------------------------------------------------
def run_E2():
    t0 = time.time()
    N = 2986
    SN = L.S_ser(N)
    sigma = 1.0 / 9.0
    out = {'N': N, 'S_N': SN, 'sigma': sigma, 'A_scales': [], 'freq_scan': [],
           'bandlimited': []}
    logN = math.log(N)

    # (a) 三个 A 的真实量级（纯代数核算）
    for k in (1, 2, 3):
        Amin = k * k * N * N           # 注记声称 A'=(x+kN)kN 的最小值
        out['A_scales'].append(dict(
            k=k, A_note_min=Amin, log_A=math.log(Amin),
            N_over_2=N / 2.0, N2_over_2=N * N / 2.0,
            note_res1_2_A_ge_k2N2=Amin,
            # 单点 N^{-w} 尺度的 A（(2.11) 中 (kN)^{-w} 与 h^{-w}K_- 相消后的净尺度）
            A_single_scale=k * N, log_single=math.log(k * N)))
    out['thresholds'] = dict(
        xi_edge=logN + 0.4, e_xi_edge=math.exp(logN + 0.4),
        N_over_2=N / 2.0, N2_over_2=N * N / 2.0,
        note_condition='e^Xi < N/2', corrected_candidate='e^Xi < N^2/2')

    B = build_kernel(sigma, 0.01, 16.0, N, SN)

    # (b) 频率扫描：Gaussian 频谱中心 xi0，测 <K> 起始位置（含正负号两向）
    centers = [0.0, 2.0, 4.0, 6.0, logN - 1.0, logN, logN + 0.4, logN + 2.0,
               2 * logN - 1.0, 2 * logN, 2 * logN + 2.0]
    centers += [-x for x in centers if x > 0]
    for xi0 in centers:
        h = h_gauss(B['s'], 0.5, xi0)
        qD, qK, qT, nn = Q_DK(B, h)
        out['freq_scan'].append(dict(xi0=xi0, e_xi0=math.exp(abs(xi0)),
                                    K_norm=float((qK / nn).real), K_raw=complex(qK),
                                    abs_K_norm=float(abs(qK / nn))))

    # (c) 严格带限（紧支撑 psi）h 的 <K>：频带边缘窗口、阈值窗口、低频窗口
    windows = [('below_N2', 0.0, logN - 1.0),
               ('edge_window', logN - 0.4, logN + 0.4),
               ('upto_edge', 0.0, logN + 0.4),
               ('upto_2logN', 0.0, 2 * logN + 1.0),
               ('edge_negative', -(logN + 0.4), -(logN - 0.4)),
               ('upto_edge_negative', -(logN + 0.4), 0.0)]
    for (name, lo, hi) in windows:
        h = h_bump(B['s'], lo, hi)
        qD, qK, qT, nn = Q_DK(B, h)
        out['bandlimited'].append(dict(window=name, lo=lo, hi=hi, Xi=max(abs(lo), abs(hi)),
                                       e_Xi=math.exp(max(abs(lo), abs(hi))),
                                       K_norm=float((qK / nn).real), abs_K_norm=float(abs(qK / nn)),
                                       norm2=nn))
    out['elapsed_s'] = time.time() - t0
    return out


# ----------------------------------------------------------------------------
# E3 w=0 常数对齐（mpmath 高精度，独立于 ll_core 的 P_N 尾项）
# ----------------------------------------------------------------------------
def _PN_mp_real(w, N):
    """实数 w>0 的 P_N(w)，mpmath primezeta，独立于 ll_core 的尾项近似。"""
    w = mp.mpf(w)
    pv = 1 + w
    p = _PRof[(N % _PRo) != 0]
    x = np.exp(-float(w) * np.log(p))
    A = float(np.sum(np.log1p(x / (p - 2)) - x / p))
    Atail = 1.5 / (XCAP * np.log(XCAP))
    B = mp.primezeta(pv) - mp.mpf(2) ** (-pv) - sum(mp.mpf(q) ** (-pv) for q in prime_factors(N))
    return mp.e ** (mp.mpf(A + Atail) + B)


def run_E3():
    t0 = time.time()
    out = {'by_N': {}, 'functional_eq_check': {}, 'llcore_PN_distortion': []}
    for N in (194, 2986, 30030):
        SN = L.S_ser(N)
        rec = {'S_N': SN, '1_over_S_N': 1.0 / SN}
        # w^2 G_N(w) 与 c0 = lim w P_N(w)
        ws = [0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]
        g2, c0w = [], []
        for w in ws:
            PN = _PN_mp_real(w, N)
            G = mp.power(mp.mpf(math.pi) / N, w) * PN * mp.zeta(1 - w)
            g2.append(float(w * w * G))
            c0w.append(float(w * PN))
        rec['w_list'] = ws
        rec['w2G_N'] = g2
        rec['wP_N'] = c0w
        # Richardson 外推（最后三点，线性于 w）
        x1, x2, x3 = ws[-3], ws[-2], ws[-1]
        y1, y2, y3 = g2[-3], g2[-2], g2[-1]
        # 拟合 a + b w（用最后两点），w->0 极限 a
        b = (y3 - y2) / (x3 - x2); a = y3 - b * x3
        rec['w2G_limit_richardson'] = float(a)
        rec['S_times_minus_w2G_limit'] = float(SN * (-a))
        c0 = 1.0 / SN
        rec['c0_theory'] = c0
        rec['S_times_c0'] = float(SN * c0)
        # D_N 与 K_N 的 1/w^2 系数、c 系数
        def K_hi(sig):
            w = 2 * sig
            X = mp.gamma((mp.mpf(3) / 2 - sig) / 2) / mp.gamma((mp.mpf(3) / 2 + sig) / 2)
            return SN * mp.power(mp.mpf(math.pi) / N, w) * _PN_mp_real(w, N) * mp.zeta(1 - w) * X ** 2
        small = []
        for sig in (0.05, 0.02, 0.01, 0.005, 0.0025, 0.001):
            w = 2 * sig
            d = L.D_N(w, N).real
            kh = float(K_hi(sig))
            small.append(dict(sigma=sig, w=w, w2_D=float(w * w * d), w2_K_hi=float(w * w * kh),
                              w_K_plus_1_over_w2=float(w * (kh + 1.0 / w ** 2))))
        rec['small_w'] = small
        # 2c 外推（最后两点线性）
        aa = [s['w_K_plus_1_over_w2'] for s in small]
        ww = [s['w'] for s in small]
        bb = (aa[-1] - aa[-2]) / (ww[-1] - ww[-2])
        rec['two_c_extrap'] = float(aa[-1] - bb * ww[-1])
        rec['c_extrap'] = float((aa[-1] - bb * ww[-1]) / 2.0)
        out['by_N'][str(N)] = rec

    # (2.11) vs (2.12) 归一化核对（高精度，核函数层，与 P_N 无关）
    # 比值 = N^{-w} zeta(w) K_-(s,z) / [(pi/N)^w zeta(1-w) X1(s)X1(z)]，K_- 用 (4.4)
    for w in (0.3, 0.5, 2.0):
        wm = mp.mpf(w)
        s = z = wm / 2
        Kminus = 2 ** (1 - wm) * mp.gamma(wm) * mp.cos(mp.pi * wm / 2) * (
            mp.gamma((mp.mpf(3) / 2 - s) / 2) / mp.gamma((mp.mpf(3) / 2 + s) / 2)) ** 2
        lhs = mp.zeta(wm) * Kminus                     # (2.11) 除公共 S(N)P_N(w)N^{-w} 后剩 zeta(w)K_-
        rhs = mp.pi ** wm * mp.zeta(1 - wm) * (
            mp.gamma((mp.mpf(3) / 2 - s) / 2) / mp.gamma((mp.mpf(3) / 2 + s) / 2)) ** 2
        out['functional_eq_check'][str(w)] = dict(lhs=complex(lhs), rhs=complex(rhs),
                                                  ratio=complex(lhs / rhs),
                                                  abs_ratio_minus_1=float(abs(lhs / rhs - 1)))

    # ll_core.P_N 在 w->0 的尾项失真（对照高精度）
    N = 2986
    for w in ws:
        PNhi = float(_PN_mp_real(w, N))
        PNll = complex(L.P_N(w, N)).real
        out['llcore_PN_distortion'].append(dict(w=w, wPN_hi=w * PNhi, wPN_ll=w * PNll,
                                                ratio_ll_over_hi=PNll / PNhi))
    out['elapsed_s'] = time.time() - t0
    return out


# ----------------------------------------------------------------------------
def _save(out):
    with open(os.path.join(HERE, 'contour.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, indent=2, default=lambda o: (
            dict(real=o.real, imag=o.imag) if isinstance(o, (complex, np.complexfloating)) else float(o)))


def main():
    print('== sprint E: explicit-kernel checks ==', flush=True)
    out = {'meta': {'root': ROOT, 'python': sys.version.split()[0],
                    'dps': mp.mp.dps, 'XCAP': XCAP}}
    _save(out)
    for name, fn in (('E1', run_E1), ('E2', run_E2), ('E3', run_E3)):
        t = time.time()
        try:
            out[name] = fn()
        except Exception as e:
            out[name] = {'error': repr(e)}
            print(f'  {name} FAILED: {e!r}', flush=True)
        else:
            print(f'  {name} done in {time.time()-t:.1f}s', flush=True)
        _save(out)
    print('  wrote contour.json', flush=True)
    # 摘要
    print('--- E1 max_rel_diff_norm by case ---')
    for c in out['E1']['cases']:
        print(f"  {c['grid']:7s} {c['h']:11s} {c['setting']:14s} "
              f"reldiff={c['max_rel_diff_norm']:.4g} PASS={c['PASS']}")
    print('--- E2 freq_scan |<K>_norm| (positive xi0) ---')
    for r in out['E2']['freq_scan']:
        if r['xi0'] >= 0:
            print(f"  xi0={r['xi0']:7.3f} |K|={r['abs_K_norm']:.5g}")
    print('--- E2 bandlimited ---')
    for r in out['E2']['bandlimited']:
        print(f"  {r['window']:20s} Xi={r['Xi']:.3f} |K|={r['abs_K_norm']:.5g}")
    print('--- E3 ---')
    for N, r in out['E3']['by_N'].items():
        print(f"  N={N}: S*c0={r['S_times_c0']:.8f} "
              f"w2G_lim={r['w2G_limit_richardson']:.6f} "
              f"S*(-lim)={r['S_times_minus_w2G_limit']:.6f} c={r['c_extrap']:.4f}")
    print('  functional-eq ratio-1:', {k: v['abs_ratio_minus_1'] for k, v in out['E3']['functional_eq_check'].items()})


if __name__ == '__main__':
    main()
