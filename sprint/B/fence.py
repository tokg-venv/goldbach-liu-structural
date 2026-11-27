#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
sprint/B/fence.py -- 对角收敛栅栏：把 c_N = ||T_N||/delta_N 的离散化不确定度压到 <0.3%。

用法：
  ./.venv/bin/python -u sprint/B/fence.py smoke     # 廉价烟测：复现基线 + 校验 LinearOperator
  ./.venv/bin/python -u sprint/B/fence.py run        # 全量栅栏（后台跑，输出 fence.json / c_extrapolation.csv）
  ./.venv/bin/python -u sprint/B/fence.py precision  # 只跑 mpmath 50 位精度对照

口径（sprint/COMMON.md / ll_core.py / CONVENTIONS.md，只读引用，不修改）：
  * 正确 D_N 管线 = s/b/sb_core.pieces_A（已修正 p=2 局部项"双减"bug；
    r/n/ncore._pieces 有此 bug，会给出错误的 1.269 平台，禁止使用）。
  * 网格 Gamma_N = {alpha+it} U {beta+it}, alpha=1/log N, beta=1/8。
  * 离散矩阵 M_ij = dt * E_N(s_i, conj(s_j)) / ((1+s_i)(1+conj(s_j))),
    E_N = P_N - D_N - K_N,  ||T_N|| = max |eig(M)|（顶特征值为负，见下）。
  * P_N 精确低秩 (2/phi) A A^H，A[:,chi]=g_chi(s_i)/(1+s_i)。
  * D_N 只依赖 w=s_i+conj(s_j)（分块 Toeplitz）；K_N 为可分离因子 x w 的函数。

性能约束（COMMON 硬约束）：
  * n<=1600 才构造稠密矩阵；n>1600 用 scipy.sparse.linalg.eigsh + LinearOperator，
    matvec 用 P 的低秩 Gram + D/K 的 FFT-Toeplitz 卷积，禁止 O(n^3) 全分解。
  * 禁止安装任何包。

关键降本：T 系列与 dt 系列各用一个"统一细网格家族"，g 矩阵与 w 查找表
每个 (N, 家族) 只算一次，所有 (T,dt) 配置按索引复用（否则每个配置都要重算
昂贵的 Hurwitz / D_N / logP_N，成本 x7）。
"""
import os, sys, json, csv, time, math, resource, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))          # 项目根
for d in (ROOT, os.path.join(ROOT, 's', 'b'), os.path.join(ROOT, 'r', 'n'),
          os.path.join(ROOT, 'atk', 'c'), os.path.join(ROOT, 'routeb'),
          os.path.join(ROOT, 'audit', 'a')):
    if d not in sys.path:
        sys.path.insert(0, d)

import numpy as np
import mpmath as mp
import ll_core as LC
import sb_core as S
import ncore as NC
import build_n2 as B2
from scipy.special import gamma as GAM
from scipy.sparse.linalg import eigsh, LinearOperator
from scipy.optimize import curve_fit

BETA = 0.125
THRESH = 2.0 / math.sqrt(3.0)                  # (S) 最紧 (eta=1/4): 1.1547005383792515
DELTA_30030_REF = 0.4323102395875476          # 论文附录 B 15 位校验值
NCHUNK = 512                                   # pieces_A 分块（避免 (nw,2000) 巨型临时数组）

# 栅栏配置（对角，不做全组合）
FAM_T  = dict(name='T',  tmax=40.0, dts=0.1,   configs=[(10.0, 0.1), (20.0, 0.1), (40.0, 0.1)])
FAM_DT = dict(name='dt', tmax=20.0, dts=0.025, configs=[(20.0, 0.1), (20.0, 0.05), (20.0, 0.025)])
NS = [22054, 30030, 26006]                     # 2p / 高合成 / 2p 且 N>e^10
GMODES = {22054: 'fft', 30030: 'direct', 26006: 'fft'}


def delta_N(N):
    return math.sqrt(LC.S_ser(N) / N) * math.log(N) ** 1.5


def peak_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # macOS: bytes; Linux: KiB
    return r / 1e6 if r > 1e7 else r / 1024.0


# ---------------------------------------------------------------------------
# Family：一个 (N, tmax, dts) 的预计算（g 矩阵 + w 查找表），全家族配置复用
# ---------------------------------------------------------------------------
class Family:
    def __init__(self, N, tmax, dts, gmode, verbose=True):
        self.N, self.tmax, self.dts = N, tmax, dts
        self.alpha = 1.0 / math.log(N)
        self.beta = BETA
        self.SN = LC.S_ser(N)
        self.phi = float(NC.totient(N))
        self.gmode = gmode
        self.ts_all = -tmax + dts * np.arange(int(round(2 * tmax / dts)) + 1)
        self.m_all = len(self.ts_all)
        self.s_all = np.concatenate([self.alpha + 1j * self.ts_all,
                                     self.beta + 1j * self.ts_all])
        t0 = time.time()
        self.g_all = S.g_matrix(N, self.s_all, gmode=gmode)   # (2*m_all, nch)
        self.g_secs = time.time() - t0

        # ---- w 查找表：依赖 (rtype=Re(s_i)+Re(s_j) 的 3 种, delta=t_i-t_j)
        OFF = self.m_all - 1
        dd = np.arange(-OFF, OFF + 1)                         # (2*m_all-1,) 整数 delta
        Re = np.array([2 * self.alpha, self.alpha + self.beta, 2 * self.beta])
        wgrid = Re[:, None] + 1j * dts * dd[None, :]          # (3, Ld)
        uw = wgrid.ravel()
        t0 = time.time()
        Dv, PNv, Zv = self._pieces_blocked(uw, N)
        self.w_secs = time.time() - t0
        Dv = Dv.reshape(3, -1); PNv = PNv.reshape(3, -1); Zv = Zv.reshape(3, -1)
        base = (N ** (-wgrid)) * self.SN * Zv * PNv
        self.Dtab = Dv
        self.Ztab = Zv
        self.G1 = base * GAM(wgrid)
        self.G2 = base / GAM(1.0 - wgrid)
        self.OFF = OFF
        self.Ld = wgrid.shape[1]

        # 可分离因子（对 s_all），配置按索引取子集
        s = self.s_all
        self.A1 = GAM(0.5 - s)
        self.B1 = 1.0 / GAM(0.5 + s)
        self.C1 = np.conj(self.B1)
        self.D1 = np.conj(self.A1)
        self.u = 1.0 / (1.0 + s)
        self.uc = np.conj(self.u)
        if verbose:
            print(f"  [Family N={N} {gmode}] m_all={self.m_all} nch={self.g_all.shape[1]} "
                  f"phi={self.phi:.0f} Ld={self.Ld} g={self.g_secs:.1f}s w={self.w_secs:.1f}s "
                  f"peak={peak_mb():.0f}MB", flush=True)

    def _pieces_blocked(self, uw, N, block=NCHUNK):
        D = np.empty(len(uw), np.complex128)
        PN = np.empty(len(uw), np.complex128)
        Z = np.empty(len(uw), np.complex128)
        for i0 in range(0, len(uw), block):
            sl = slice(i0, min(i0 + block, len(uw)))
            d, p, z = S.pieces_A(uw[sl], N)   # (D_N, exp(logP_N), zeta(w)) -- 正确管线
            D[sl], PN[sl], Z[sl] = d, p, z
        return D, PN, Z


# ---------------------------------------------------------------------------
# Config：某个 (T,dt) 配置。n<=1600 -> 稠密 eigvalsh；n>1600 -> eigsh+LinearOperator
# ---------------------------------------------------------------------------
class Config:
    def __init__(self, fam, T, dt):
        self.fam = fam
        self.T, self.dt = T, dt
        step = int(round(dt / fam.dts))
        sel0 = int(round((fam.tmax - T) / fam.dts))
        m = int(round(2 * T / dt)) + 1
        sel = sel0 + step * np.arange(m)
        assert sel.min() >= 0 and sel.max() < fam.m_all, (T, dt, sel.min(), sel.max())
        self.m, self.n, self.sel, self.step = m, 2 * m, sel, step

        ia = np.concatenate([sel, fam.m_all + sel])
        self.s = fam.s_all[ia]
        self.g = fam.g_all[ia]
        self.A1, self.B1 = fam.A1[ia], fam.B1[ia]
        self.C1, self.D1 = fam.C1[ia], fam.D1[ia]
        self.u, self.uc = fam.u[ia], fam.uc[ia]
        self.Atilde = self.g * self.u[:, None]          # (n,nch) 低秩 Gram 因子
        self.phi, self.N = fam.phi, fam.N

        d = np.arange(-(m - 1), m)                        # (2m-1,) delta = k-l
        tindex = self.step * d + fam.OFF                  # 查表列索引
        assert tindex.min() >= 0 and tindex.max() < fam.Ld
        self.F_D = fam.Dtab[:, tindex]
        self.F_G1 = fam.G1[:, tindex]
        self.F_G2 = fam.G2[:, tindex]
        self.rt = np.array([[0, 1], [1, 2]])             # rtype(a,b): aa=0, cross=1, bb=2

        self.L = 1 << (int(2 * m - 1).bit_length())
        self.FTAB = dict(D=self.F_D, G1=self.F_G1, G2=self.F_G2)
        # FFT 谱仅用于"数值稳定性对照"（fence.py 报告 §FFT 不稳定），主 matvec 不用。
        self.spec = {}
        for key, F in self.FTAB.items():
            self.spec[key] = [[self._spectrum(F[self.rt[a, b]]) for b in (0, 1)]
                              for a in (0, 1)]

    def _spectrum(self, f):
        m = self.m
        c = np.zeros(self.L, np.complex128)
        c[:m] = f[(m - 1):(2 * m - 1)]                    # delta = 0..m-1
        c[self.L - (m - 1):self.L] = f[:(m - 1)]          # delta = -(m-1)..-1
        return np.fft.fft(c)

    def _conv(self, key, x):
        """分块 Toeplitz 卷积 y_i = sum_j F[rtype(i,j), delta(i,j)] x_j，直接对角循环。

        不用 FFT：G2(w)=base/Gamma(1-w) 在 |Im w| 大时可达 1e53，circulant-FFT
        会把 1e27 级舍入噪声泄漏到所有输出行（真值为 O(1) 的行被彻底污染）。
        直接按 delta=k-l 逐对角线累加，每行只涉及自身量级的项，数值稳定；
        仍是 O(n^2) 结构化 matvec、O(n) 内存，不做 O(n^3) 全分解（COMMON 合规）。
        """
        m = self.m
        F = self.FTAB[key]
        y = np.zeros(self.n, np.complex128)
        rt = self.rt
        for d in range(-(m - 1), m):
            j = d + m - 1
            k0 = d if d >= 0 else 0
            k1 = (m - 1) if d >= 0 else (m - 1 + d)
            if k0 > k1:
                continue
            l0, l1 = k0 - d, k1 - d
            for a in (0, 1):
                ya = y[a * m + k0: a * m + k1 + 1]
                ya += F[rt[a, 0], j] * x[l0:l1 + 1]
                ya += F[rt[a, 1], j] * x[m + l0: m + l1 + 1]
        return y

    def _conv_fft(self, key, x):
        """(仅诊断) circulant-FFT 版 Toeplitz 卷积，用于量化 G2 的 FFT 不稳定。"""
        m = self.m
        X0 = np.fft.fft(x[:m], self.L)
        X1 = np.fft.fft(x[m:], self.L)
        sp = self.spec[key]
        y0 = np.fft.ifft(sp[0][0] * X0 + sp[0][1] * X1)[:m]
        y1 = np.fft.ifft(sp[1][0] * X0 + sp[1][1] * X1)[:m]
        return np.concatenate([y0, y1])

    def conv_stability_probe(self):
        """对照：FFT 卷积 vs 直接卷积在各核上的相对差（G2 应显著爆炸）。"""
        rng = np.random.default_rng(11)
        x = rng.standard_normal(self.n) + 1j * rng.standard_normal(self.n)
        out = {}
        for key in ('D', 'G1', 'G2'):
            a = self._conv(key, x)
            b = self._conv_fft(key, x)
            out[key] = float(np.linalg.norm(a - b) / np.linalg.norm(a))
        return out

    def mv_parts(self, v):
        """返回 (M_P v, M_D v, M_K v)，使 M v = M_P v - M_D v - M_K v。"""
        dt, phi = self.dt, self.phi
        yP = dt * (2.0 / phi) * (self.Atilde @ (self.Atilde.conj().T @ v))
        yD = dt * self.u * self._conv('D', self.uc * v)
        qC, qD = self.C1 * self.uc, self.D1 * self.uc
        pA, pB = self.u * self.A1, self.u * self.B1
        c1 = self._conv('G1', qC * v)
        c2 = self._conv('G1', qD * v)
        c3 = self._conv('G2', qD * v)
        yK = dt * (pA * c1 + pB * c2 - pA * c3)
        return yP, yD, yK

    def matvec(self, v):
        yP, yD, yK = self.mv_parts(v)
        return yP - yD - yK

    # ---- 稠密算子（仅 n<=1600）：也用于分块范数 / 相消 / 精度对照 ----
    def dense(self):
        m, n = self.m, self.n
        dm = self.step * (np.arange(m)[:, None] - np.arange(m)[None, :]) + self.fam.OFF
        Dmat = np.empty((n, n), np.complex128)
        G1m = np.empty((n, n), np.complex128)
        G2m = np.empty((n, n), np.complex128)
        for a in (0, 1):
            for b in (0, 1):
                sl = slice(a * m, (a + 1) * m); sr = slice(b * m, (b + 1) * m)
                rt = self.rt[a, b]
                Dmat[sl, sr] = self.fam.Dtab[rt, dm]
                G1m[sl, sr] = self.fam.G1[rt, dm]
                G2m[sl, sr] = self.fam.G2[rt, dm]
        ds = self.u[:, None] * self.uc[None, :]
        Pfull = self.dt * (2.0 / self.phi) * (self.Atilde @ self.Atilde.conj().T)
        Dfull = self.dt * ds * Dmat
        Kfull = self.dt * ds * (G1m * (self.A1[:, None] * self.C1[None, :]
                                       + self.B1[:, None] * self.D1[None, :])
                                - G2m * (self.A1[:, None] * self.D1[None, :]))
        M = Pfull - Dfull - Kfull
        herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
        M = 0.5 * (M + M.conj().T)
        return M, (Pfull, Dfull, Kfull), herm

    def solve_dense(self):
        M, parts, herm = self.dense()
        ev, evec = np.linalg.eigh(M)
        j = int(np.argmax(np.abs(ev)))
        lam, v = float(ev[j]), evec[:, j]
        P, D, K = parts
        qP = float(np.vdot(v, P @ v).real)
        qD = float(np.vdot(v, D @ v).real)
        qK = float(np.vdot(v, K @ v).real)
        return self._diag(M, parts, lam, v, qP, qD, qK, herm, 'dense')

    def solve_lo(self, verify_dense=False):
        n = self.n
        LO = LinearOperator((n, n), matvec=self.matvec, dtype=np.complex128)
        rng = np.random.default_rng(12345)
        v0 = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        kw = dict(k=1, tol=1e-11, maxiter=20000, v0=v0, return_eigenvectors=True)
        la, va = eigsh(LO, which='LA', **kw)
        sa, vsa = eigsh(LO, which='SA', **kw)
        if abs(sa[0]) >= abs(la[0]):
            lam, v = float(sa[0]), vsa[:, 0]
        else:
            lam, v = float(la[0]), va[:, 0]
        yP, yD, yK = self.mv_parts(v)
        qP = float(np.vdot(v, yP).real)
        qD = float(np.vdot(v, yD).real)
        qK = float(np.vdot(v, yK).real)
        # Hermitian 残差（随机探针）
        w = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        herm = abs(np.vdot(w, self.matvec(v)) - np.vdot(self.matvec(w), v)) / \
               (np.linalg.norm(w) * np.linalg.norm(v) * np.abs(lam) + 1e-300)
        out = self._diag(None, None, lam, v, qP, qD, qK, float(herm), 'eigsh+LinearOperator')
        if verify_dense and n <= 1600:
            dref = self.solve_dense()
            out['lo_vs_dense_reldiff'] = abs(out['normT'] - dref['normT']) / abs(dref['normT'])
            out['dense_normT'] = dref['normT']
        return out

    def _diag(self, M, parts, lam, v, qP, qD, qK, herm, method):
        normT = abs(lam)
        cancel = (abs(qP) + abs(qD) + abs(qK)) / (abs(qP - qD - qK) + 1e-300)
        out = dict(N=self.N, T=self.T, dt=self.dt, n=self.n, method=method,
                   normT=normT, lam_top=lam, c=normT / delta_N(self.N),
                   qP=qP, qD=qD, qK=qK, qT=qP - qD - qK,
                   cancel_ratio=cancel, herm=herm)
        if M is not None:
            m = self.m
            Maa = M[:m, :m]; Mbb = M[m:, m:]; Mab = M[:m, m:]
            naa = float(np.abs(np.linalg.eigvalsh(Maa)).max())
            nbb = float(np.abs(np.linalg.eigvalsh(Mbb)).max())
            ncross = float(np.linalg.svd(Mab, compute_uv=False).max())
            out.update(norm_aa=naa, norm_bb=nbb, norm_cross=ncross,
                        beta_share=(normT - naa) / normT,
                        cross_share=ncross / normT, bb_share=nbb / normT)
        return out

    def run(self, verify_lo=False):
        t0 = time.time()
        dense_ok = self.n <= 1600
        if dense_ok:
            out = self.solve_dense()
            if verify_lo:                     # 交叉验证 LO 与稠密（含 matvec 逐点）
                lo = self.solve_lo()
                out['lo_vs_dense_reldiff'] = abs(lo['normT'] - out['normT']) / out['normT']
                out['lo_normT'] = lo['normT']
                M = self.dense()[0]
                rng = np.random.default_rng(99)
                v = rng.standard_normal(self.n) + 1j * rng.standard_normal(self.n)
                out['matvec_vs_dense_reldiff'] = float(
                    np.linalg.norm(self.matvec(v) - M @ v) / np.linalg.norm(M @ v))
                out['conv_fft_instability'] = self.conv_stability_probe()
        else:
            out = self.solve_lo()
        out['secs'] = time.time() - t0
        out['peak_mb'] = peak_mb()
        out['family_prep_g_secs'] = self.fam.g_secs
        out['family_prep_w_secs'] = self.fam.w_secs
        return out


# ---------------------------------------------------------------------------
# 外推
# ---------------------------------------------------------------------------
def fit_T(Ts, cs):
    Ts = np.array(Ts, float); cs = np.array(cs, float)
    # 模型 1: c(T) = c_inf - A/T  （线性于 1/T，最小二乘截距）
    x = 1.0 / Ts
    Amat = np.vstack([np.ones_like(x), x]).T
    coef, *_ = np.linalg.lstsq(Amat, cs, rcond=None)
    cinf_1overT = float(coef[0])
    res1 = float(np.max(np.abs(cs - Amat @ coef)))
    # 模型 2: 几何衰减 c(T) = c_inf - A*exp(-k*T)
    cinf_geo = None; res2 = None; k_geo = None
    try:
        def geo(T, cinf, A, k):
            return cinf - A * np.exp(-k * T)
        popt, _ = curve_fit(geo, Ts, cs, p0=[cs[-1] + 0.01, 0.1, 0.05],
                            maxfev=20000)
        cinf_geo = float(popt[0]); k_geo = float(popt[2]); A_geo = float(popt[1])
        if not (A_geo >= 0 and k_geo > 0):     # 不合理的拟合参数则弃用
            cinf_geo = None
        else:
            res2 = float(np.max(np.abs(cs - geo(Ts, *popt))))
    except Exception:
        pass
    # 三点 Richardson（几何，解析解 u=e^{-10k}, r=Delta2/Delta1=u(1+u)）
    cinf_rich = None
    if len(Ts) == 3:
        d1 = cs[1] - cs[0]; d2 = cs[2] - cs[1]
        if d1 != 0 and d2 / d1 > 0:
            r = d2 / d1
            u = (-1 + math.sqrt(1 + 4 * r)) / 2
            if 0 < u < 1:
                cinf_rich = float(cs[2] + d2 * u * u / (1 - u * u))
    vals = [v for v in (cinf_1overT, cinf_geo, cinf_rich) if v is not None]
    return dict(cinf_1overT=cinf_1overT, cinf_geo=cinf_geo, k_geo=k_geo,
                cinf_richardson_geo=cinf_rich,
                cinf_min=min(vals), cinf_max=max(vals),
                resid_1overT=res1, resid_geo=res2,
                T_direction=('increase' if cs[-1] > cs[0] else 'decrease'))


def fit_dt(dts, cs):
    dts = np.array(dts, float); cs = np.array(cs, float)
    x = dts ** 2
    Amat = np.vstack([np.ones_like(x), x]).T
    coef, *_ = np.linalg.lstsq(Amat, cs, rcond=None)
    cinf = float(coef[0]); B = float(coef[1])
    return dict(cinf_dt0=cinf, B_dt2=B,
                resid=float(np.max(np.abs(cs - Amat @ coef))),
                dt_direction=('increase' if cs[-1] > cs[0] else 'decrease'))


# ---------------------------------------------------------------------------
# mpmath 50 位精度对照
# ---------------------------------------------------------------------------
def precision_checks(N=22054):
    mp.mp.dps = 50
    out = {'N': N, 'dps': 50,
           'longdouble_nmant': int(np.finfo(np.longdouble).nmant),
           'float64_nmant': int(np.finfo(np.float64).nmant)}
    out['longdouble_is_float64'] = (np.finfo(np.longdouble).nmant == 52)

    # (1) Hurwitz zeta vs mpmath 50 位
    hur = []
    for s in [0.6 + 3.1j, 1.1 + 0j, 0.55 - 12j, 0.25 + 40j, 0.125 + 0.7j]:
        for a in [1 / 97, 5 / 97, 0.7, 1 / 30030]:
            fv = complex(LC.hurwitz(s, np.array([a]))[0])
            rv = complex(mp.zeta(mp.mpc(s), mp.mpf(a)))
            hur.append(abs(fv - rv) / (abs(rv) + 1e-300))
    out['hurwitz_max_rel'] = max(hur)

    # (2) zeta_c(w) vs mpmath
    zz = []
    for w in [0.25 + 0.3j, 0.225 - 2.0j, 0.2 + 12.0j, 0.25 + 80j, 0.125 + 1.1j]:
        fv = LC.zeta_c(w); rv = complex(mp.zeta(mp.mpc(w)))
        zz.append(abs(fv - rv) / (abs(rv) + 1e-300))
    out['zeta_max_rel'] = max(zz)

    # (3) D_N(w, None) vs mpmath 50 位（Psi 级数，独立于 ll_core._Psi_mp）
    def Psi_mp(s):
        z = mp.zeta(s); z1 = mp.zeta(s, derivative=1); z2 = mp.zeta(s, derivative=2)
        return z2 / z - (z1 / z) ** 2
    def D_N_mp(w):
        s = mp.mpc(w)
        tot = mp.mpc(0)
        for m in range(1, len(LC.C_COEFF) + 1):
            c = LC.C_COEFF[m - 1]
            if c == 0:
                continue
            tot += c * Psi_mp(m * (1 + s))
        # p=2 局部项（D_N(w,None) 已扣除）
        r = mp.mpf(2) ** (-(1 + s))
        tot -= mp.log(2) ** 2 * r / (1 - r)
        return tot
    dd = []
    for w in [0.25 + 0.3j, 0.225 - 2.0j, 0.2 + 12.0j, 0.25 + 40j, 0.3 + 0j]:
        fv = LC.D_N(w, None); rv = complex(D_N_mp(mp.mpc(w)))
        dd.append(abs(fv - rv) / (abs(rv) + 1e-300))
    out['D_N_max_rel'] = max(dd)

    # (4) P_N(w,N): 两条独立管线 logPN_A vs logPN_B
    ws = np.array([0.25 + 0.3j, 0.225 - 2.0j, 0.2 + 12.0j, 0.3 + 0j])
    la = B2.logPN_A(ws, N); lb = B2.logPN_B(ws, N)
    out['logPN_A_vs_B_max_abs'] = float(np.max(np.abs(la - lb)))
    out['P_N_A_vs_B_max_rel'] = float(np.max(np.abs(np.exp(la) - np.exp(lb)) / np.abs(np.exp(lb))))

    # (5) K_N_beta: float64 Gamma vs mpmath 50 位 Gamma
    SN = LC.S_ser(N)
    kk = []
    for s, z in [(0.25 + 0.3j, 0.125 - 0.1j), (0.2 + 5j, 0.125 + 2j)]:
        fv = LC.K_N_beta(s, z, SN, N)
        w = mp.mpc(s) + mp.mpc(z)
        G = mp.gamma
        Km = (G(mp.mpf('0.5') - mp.mpc(s)) * G(w) / G(mp.mpf('0.5') + mp.mpc(z))
              + G(mp.mpf('0.5') - mp.mpc(z)) * G(w) / G(mp.mpf('0.5') + mp.mpc(s))
              - G(mp.mpf('0.5') - mp.mpc(s)) * G(mp.mpf('0.5') - mp.mpc(z)) / G(1 - w))
        # zeta / P_N 也用 mpmath 重算
        Zm = mp.zeta(w)
        pm = mp.mpc(1)
        for p in LC.primes_upto(2000):
            if p > 2 and N % int(p):
                pm *= (1 + mp.mpf(int(p)) ** (-w) / (int(p) - 2))
        rv = complex(mp.mpc(N) ** (-w) * mp.mpf(SN) * Zm * pm * Km)
        kk.append(abs(fv - rv) / (abs(rv) + 1e-300))
    out['K_N_beta_mp_max_rel'] = max(kk) if kk else None
    mp.mp.dps = 25
    return out


def mpmath_end_to_end(cfg):
    """端到端 mpmath 50 位对照：在一个降采样小网格上，把 P/D/K 的 float64 值
    提升到 50 位做 P-D-K 相消 + eighe，检验 float64 的相消/特征求解是否污染 ||T||。"""
    # 取该 family 的一个小 T 配置（烟测用），或对本 cfg 降采样
    sub = max(1, cfg.m // 40)
    idx = np.concatenate([np.arange(0, cfg.m, sub),
                          cfg.m + np.arange(0, cfg.m, sub)])
    mm = len(idx) // 2
    M, parts, _ = cfg.dense()
    Ms = M[np.ix_(idx, idx)]
    Ps = parts[0][np.ix_(idx, idx)]
    Ds = parts[1][np.ix_(idx, idx)]
    Ks = parts[2][np.ix_(idx, idx)]
    ev_f64 = float(np.abs(np.linalg.eigvalsh(Ms)).max())
    mp.mp.dps = 50
    n = len(idx)
    Pm = mp.matrix(n, n); Dm = mp.matrix(n, n); Km = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            Pm[i, j] = mp.mpc(Ps[i, j].real, Ps[i, j].imag)
            Dm[i, j] = mp.mpc(Ds[i, j].real, Ds[i, j].imag)
            Km[i, j] = mp.mpc(Ks[i, j].real, Ks[i, j].imag)
    Mm = Pm - Dm - Km                       # 50 位完成相消
    Mm = (Mm + Mm.H) / 2
    E, _ = mp.eighe(Mm)
    ev_mp = max(abs(complex(e)) for e in E)
    mp.mp.dps = 25
    return dict(n_reduced=n, normT_float64=ev_f64, normT_mpmath50=float(ev_mp),
                rel_diff=abs(ev_f64 - float(ev_mp)) / ev_f64)


# ---------------------------------------------------------------------------
# 主驱动
# ---------------------------------------------------------------------------
def run_fence(mode='run'):
    results = dict(mode=mode, thresh_S=THRESH,
                    delta_30030=delta_N(30030),
                    delta_30030_ref=DELTA_30030_REF,
                    delta_30030_reldiff=abs(delta_N(30030) - DELTA_30030_REF) / DELTA_30030_REF,
                    rows=[], families=[], fits={}, precision=None, mpmath_e2e=None)
    t_start = time.time()

    if mode == 'smoke':
        ns = [22054]
        famspecs = [FAM_T]
        cfg_filter = lambda T, dt: (T, dt) in [(10.0, 0.1), (20.0, 0.1)]
    else:
        ns = NS
        famspecs = [FAM_T, FAM_DT]
        cfg_filter = lambda T, dt: True

    for N in ns:
        for fs in famspecs:
            fam = Family(N, fs['tmax'], fs['dts'], GMODES[N])
            results['families'].append(dict(N=N, family=fs['name'],
                                            tmax=fs['tmax'], dts=fs['dts'],
                                            m_all=fam.m_all, nch=int(fam.g_all.shape[1]),
                                            g_secs=fam.g_secs, w_secs=fam.w_secs))
            for (T, dt) in fs['configs']:
                if not cfg_filter(T, dt):
                    continue
                cfg = Config(fam, T, dt)
                verify = (mode == 'smoke')            # 烟测时校验 LO 与稠密一致
                r = cfg.run(verify_lo=verify)
                results['rows'].append(r)
                print(f"  [cfg] N={N} fam={fs['name']} T={T:g} dt={dt:g} n={r['n']:5d} "
                      f"{r['method']:>20s} ||T||={r['normT']:.9f} c={r['c']:.7f} "
                      f"herm={r['herm']:.1e} cancel={r['cancel_ratio']:.1f} "
                      f"secs={r['secs']:.1f} peak={r['peak_mb']:.0f}MB"
                      + (f" LO/dense={r.get('lo_vs_dense_reldiff'):.2e}"
                         if 'lo_vs_dense_reldiff' in r else ''), flush=True)
                if mode == 'smoke' and T == 10.0:
                    results['mpmath_e2e'] = mpmath_end_to_end(cfg)

    # ---- 外推（仅 full 模式）----
    if mode == 'run':
        for N in ns:
            rowsT = [r for r in results['rows'] if r['N'] == N and r['dt'] == 0.1 and r['T'] in (10, 20, 40)]
            rowsD = [r for r in results['rows'] if r['N'] == N and r['T'] == 20 and r['dt'] in (0.1, 0.05, 0.025)]
            fT = fit_T([r['T'] for r in rowsT], [r['c'] for r in rowsT]) if len(rowsT) >= 2 else None
            fD = fit_dt([r['dt'] for r in rowsD], [r['c'] for r in rowsD]) if len(rowsD) >= 2 else None
            entry = dict(fit_T=fT, fit_dt=fD)
            if fT and fD:
                # dt 修正量（在 T=20 上测得的 dt->0 外推修正），叠加到 T 外推
                c20_01 = [r['c'] for r in rowsD if r['dt'] == 0.1][0]
                d_dt = fD['cinf_dt0'] - c20_01
                entry['dt_correction'] = d_dt
                entry['cinf_combined_min'] = fT['cinf_min'] + d_dt
                entry['cinf_combined_max'] = fT['cinf_max'] + d_dt
            results['fits'][str(N)] = entry

    # ---- 精度对照（1 个 N）----
    if mode in ('run', 'precision'):
        results['precision'] = precision_checks(22054)
        if mode == 'precision':
            fam = Family(22054, 10.0, 0.1, 'fft')
            cfg = Config(fam, 10.0, 0.1)
            results['mpmath_e2e'] = mpmath_end_to_end(cfg)

    results['total_secs'] = time.time() - t_start
    return results


def write_outputs(results, mode):
    if mode == 'precision':
        print(json.dumps(results, indent=1, ensure_ascii=False, default=float))
        return
    with open(os.path.join(HERE, 'fence.json'), 'w') as f:
        json.dump(results, f, indent=1, ensure_ascii=False, default=float)
    # c_extrapolation.csv：所有观测点 + 每个 N 的外推摘要
    with open(os.path.join(HERE, 'c_extrapolation.csv'), 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['kind', 'N', 'family', 'T', 'dt', 'n', 'method', 'normT', 'c',
                    'cancel_ratio', 'herm', 'secs', 'peak_mb',
                    'model', 'cinf', 'resid', 'note'])
        for r in results['rows']:
            fam = 'T' if r['dt'] == 0.1 else 'dt'
            w.writerow(['obs', r['N'], fam, r['T'], r['dt'], r['n'], r['method'],
                        f"{r['normT']:.12f}", f"{r['c']:.10f}",
                        f"{r['cancel_ratio']:.2f}", f"{r['herm']:.2e}",
                        f"{r['secs']:.1f}", f"{r['peak_mb']:.0f}", '', '', '', ''])
        for Nk, e in results['fits'].items():
            for model, key, resid in (
                ('c_inf - A/T', 'cinf_1overT', 'resid_1overT'),
                ('c_inf - A*exp(-kT)', 'cinf_geo', 'resid_geo'),
                ('Richardson-geometric', 'cinf_richardson_geo', ''),
            ):
                if e.get('fit_T') and e['fit_T'].get(key) is not None:
                    w.writerow(['fit_T', Nk, 'T', '', '', '', '', '', '',
                                '', '', '', '', model,
                                f"{e['fit_T'][key]:.10f}",
                                f"{e['fit_T'].get(resid, ''):.3e}" if resid else '', ''])
            if e.get('fit_dt'):
                w.writerow(['fit_dt', Nk, 'dt', '', '', '', '', '', '',
                            '', '', '', '', 'c_inf + B*dt^2',
                            f"{e['fit_dt']['cinf_dt0']:.10f}",
                            f"{e['fit_dt']['resid']:.3e}", ''])
            if 'cinf_combined_min' in e:
                w.writerow(['combined', Nk, 'T+dt', '', '', '', '', '', '',
                            '', '', '', '', 'c_inf(T)+dt_corr',
                            f"[{e['cinf_combined_min']:.8f},{e['cinf_combined_max']:.8f}]",
                            '', ''])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', nargs='?', default='run',
                    choices=['smoke', 'run', 'precision'])
    args = ap.parse_args()
    print(f"== fence.py mode={args.mode}  thresh(S)={THRESH:.10f} ==", flush=True)
    results = run_fence(args.mode)
    write_outputs(results, args.mode)
    print(f"== DONE total={results['total_secs']:.1f}s ==", flush=True)


if __name__ == '__main__':
    main()
