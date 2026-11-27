
"""rig3/checks.py — 延拓定理的数值自检(rig3/report.md §9).

不验证恒等式本身(那需要 T_N 管线),而是验证延拓证明用到的引理:
  A. rig2 认证用的 P1 对确实满足延拓定理的假设 (W^{1,2}_c, C^0, 支撑分离).
  B. 点值约定的内在性: 同一连续 P1 函数在加密网格上(函数不变)给出相同的 RHS/范数.
  B'. 饱和性引理: L0,K0 放宽超过 L_+,Kmax 后 RHS 逐位不变.
  C. 磨光逼近: f_d = f*rho_d, g_d = sqrt(u) psi_d 是 C_c^inf; RHS_d -> RHS_0,
     ||v_fd - v_f|| -> 0, ||v_gd - v_g|| -> 0, 速率 ~ delta^{1/2}
     (配置取 b_f+b_g = 2.0 恰为整数, 故光滑逼近会多出 k=2 与 l=2 项 ——
      这正是延拓证明"截断随支撑漂移"这一细节的数值对应.)
  D. 反例: 有跳跃的分片线性函数, Riesz 能量按 1/h 发散 => v_f 不属于 H_N,
     故"连续 P1 + 连续代表元点值"是唯一与算子矩阵元相容的约定.

口径: 只用 (i) 整数 Lambda 筛法 (ii) 一维求积 (iii) 显式奇异级数. 不用 T_N 管线.
运行: ./.venv/bin/python rig3/checks.py
"""
import json
import math

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad

C2 = 0.6601618158468696
LEG60 = leggauss(60)


# ----------------------------------------------------------------------------
# 1. 基础设施
# ----------------------------------------------------------------------------
def sieve_lambda(nmax):
    spf = np.arange(nmax + 1, dtype=np.int64)
    for i in range(2, int(nmax ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, nmax + 1, i):
                if spf[j] == j:
                    spf[j] = i
    Lam = np.zeros(nmax + 1)
    for i in range(2, nmax + 1):
        p = int(spf[i])
        x = i
        while x % p == 0:
            x //= p
        if x == 1:
            Lam[i] = math.log(p)
    return Lam


def S_sing(n):
    s = 2.0 * C2
    x = int(n)
    while x % 2 == 0:
        x //= 2
    p = 3
    while p * p <= x:
        if x % p == 0:
            s *= (p - 1.0) / (p - 2.0)
            while x % p == 0:
                x //= p
        p += 2
    if x > 2:
        s *= (x - 1.0) / (x - 2.0)
    return s


def gauss(f, a, b, leg):
    xg, wg = leg
    t = 0.5 * (b - a) * xg + 0.5 * (a + b)
    return float(np.dot(0.5 * (b - a) * wg, f(t)))


def iquad(f, lo, hi, points=()):
    pts = sorted(float(p) for p in points if lo < p < hi)
    if hi <= lo:
        return 0.0
    v, _ = quad(f, lo, hi, points=pts, epsabs=1e-14, epsrel=1e-12, limit=400)
    return float(v)


# ----------------------------------------------------------------------------
# 2. P1 函数 (连续; 点值 = 连续代表元的值)
# ----------------------------------------------------------------------------
class P1:
    def __init__(self, nodes, vals, name=""):
        self.x = np.asarray(nodes, float)
        self.v = np.asarray(vals, float)
        self.name = name
        assert self.x.shape == self.v.shape and len(self.x) >= 2
        assert np.all(np.diff(self.x) > 0)
        self.a, self.b = float(self.x[0]), float(self.x[-1])
        self.slope = np.diff(self.v) / np.diff(self.x)

    def __call__(self, u):
        u = np.atleast_1d(np.asarray(u, float))
        out = np.zeros_like(u)
        m = (u >= self.a) & (u <= self.b)
        if np.any(m):
            uu = u[m]
            j = np.clip(np.searchsorted(self.x, uu) - 1, 0, len(self.x) - 2)
            h = self.x[j + 1] - self.x[j]
            t = (uu - self.x[j]) / h
            out[m] = self.v[j] * (1.0 - t) + self.v[j + 1] * t
        return out

    def deriv(self, u):
        u = np.atleast_1d(np.asarray(u, float))
        out = np.zeros_like(u)
        m = (u >= self.a) & (u <= self.b)
        if np.any(m):
            j = np.clip(np.searchsorted(self.x, u[m]) - 1, 0, len(self.x) - 2)
            out[m] = self.slope[j]
        return out

    def odd_breakpoints(self, k, widen=1.0):
        return set(float(x) for x in self.x)

    def refine(self):
        mid = 0.5 * (self.x[:-1] + self.x[1:])
        val = 0.5 * (self.v[:-1] + self.v[1:])
        X = np.empty(2 * len(self.x) - 1)
        V = np.empty(2 * len(self.x) - 1)
        X[0::2], X[1::2] = self.x, mid
        V[0::2], V[1::2] = self.v, val
        return P1(X, V, self.name + "_ref")


class SqrtTimesP1(P1):
    def __call__(self, u):
        return np.sqrt(np.maximum(np.atleast_1d(np.asarray(u, float)), 0.0)) * P1.__call__(self, u)


# ----------------------------------------------------------------------------
# 3. 磨光 (C^inf 逼近): f_d = f * rho_d, 支撑扩大 d
# ----------------------------------------------------------------------------
def _bump(s):
    s = np.asarray(s, float)
    out = np.zeros_like(s)
    m = np.abs(s) < 1.0
    out[m] = np.exp(-1.0 / (1.0 - s[m] ** 2))
    return out


_RHO_NORM = gauss(lambda s: _bump(s), -1.0, 1.0, leggauss(200))


def _conv(smooth, u, derivative=False):
    """(f*rho_d)(u) 或 (f'*rho_d)(u); 按 f 的节点把 t 积分分段."""
    p1 = smooth.base
    delta = smooth.delta
    u = np.atleast_1d(np.asarray(u, float))
    xg, wg = LEG60
    val = np.zeros_like(u)
    for idx, uu in enumerate(u):
        bp = [-delta, delta]
        for xj in p1.x:
            t = uu - xj
            if -delta < t < delta:
                bp.append(t)
        bp = np.unique(np.array(bp))
        acc = 0.0
        for p, q in zip(bp[:-1], bp[1:]):
            if q - p <= 0:
                continue
            t = 0.5 * (q - p) * xg + 0.5 * (p + q)
            w = 0.5 * (q - p) * wg * _bump(t / delta) / (delta * _RHO_NORM)
            acc += float(np.dot(w, p1.deriv(uu - t) if derivative else p1(uu - t)))
        val[idx] = acc
    return val


class SmoothApprox:
    def __init__(self, p1, delta):
        self.base, self.delta = p1, delta
        self.a, self.b = p1.a - delta, p1.b + delta

    def __call__(self, u):
        return _conv(self, u, False)

    def evalf(self, u):
        return self(u)

    def evald(self, u):
        return _conv(self, u, True)

    def deriv(self, u):          # 与 P1 接口统一
        return self.evald(u)

    def odd_breakpoints(self, k, widen=4.0):
        pts = set()
        for x in self.base.x:
            for t in (x - widen * self.delta, x + widen * self.delta):
                pts.add(float(t))
        return pts


class SmoothG:
    def __init__(self, psi_p1, delta):
        self.psi = SmoothApprox(psi_p1, delta)
        self.delta = delta
        self.a, self.b = psi_p1.a - delta, psi_p1.b + delta

    def __call__(self, u):
        u = np.atleast_1d(np.asarray(u, float))
        return np.sqrt(np.maximum(u, 0.0)) * self.psi.evalf(u)

    def odd_breakpoints(self, k, widen=4.0):
        pts = set()
        for x in self.psi.base.x:
            for t in (x - k, k - x, x - k - widen * self.delta,
                      x - k + widen * self.delta, k - x - widen * self.delta,
                      k - x + widen * self.delta):
                pts.add(float(t))
        return pts


# ----------------------------------------------------------------------------
# 4. 恒等式右端
# ----------------------------------------------------------------------------
def J_integral(f, g, k):
    if k <= 0:
        return 0.0
    total = 0.0
    lo, hi = max(f.a, g.a - k), min(f.b, g.b - k)
    if hi > lo:
        pts = f.odd_breakpoints(k, 1.0) | g.odd_breakpoints(k, 1.0)
        total += iquad(lambda u: float(f(u)[0]) * float(g(u + k)[0]), lo, hi, pts)
    lo, hi = max(f.a, k - g.b), min(f.b, k - g.a)
    if hi > lo:
        pts = f.odd_breakpoints(k, 1.0) | g.odd_breakpoints(k, 1.0)
        total -= iquad(lambda u: float(f(u)[0]) * float(g(k - u)[0]), lo, hi, pts)
    return total


def rhs(N, f, g, Lam, L0=6, K0=6):
    arith = 0.0
    nmax = len(Lam) - 1
    for m in range(1, int(math.floor(f.b * N)) + 1):
        if math.gcd(m, N) != 1:
            continue
        lm = Lam[m]
        if lm == 0.0:
            continue
        fm = float(f(m / N)[0])
        if fm == 0.0:
            continue
        s1 = s2 = 0.0
        for l in range(1, L0 + 1):
            n1 = m + l * N
            if n1 > nmax or n1 / N > g.b:
                break
            if Lam[n1] != 0.0:
                s1 += Lam[n1] * float(g(n1 / N)[0])
            n2 = l * N - m
            if n1 <= nmax and n2 >= 1 and n2 / N >= g.a and Lam[n2] != 0.0:
                s2 += Lam[n2] * float(g(n2 / N)[0])
        arith += lm * fm * (s1 - s2)
    arith /= N
    model = 0.0
    for k in range(1, K0 + 1):
        model += S_sing(k * N) * J_integral(f, g, k)
    return arith, model, arith - model


# ----------------------------------------------------------------------------
# 5. Riesz 能量的显式公式 (rig1 (1.1))
# ----------------------------------------------------------------------------
def kappa(N, u, alpha, Delta):
    Nu = N * u
    return Nu ** (2 * alpha) / (1.0 + Nu ** (-2 * Delta))


def energy_f(N, f, alpha, Delta):
    def integrand(u):
        return kappa(N, u, alpha, Delta) * (float(f(u)[0]) / 2.0 - u * float(f.deriv(u)[0])) ** 2
    pts = f.odd_breakpoints(0, 4.0)
    return iquad(integrand, f.a, f.b, pts) / (2 * math.pi)


def energy_psi(N, psi, alpha, Delta):
    def integrand(u):
        return kappa(N, u, alpha, Delta) * u ** 3 * float(psi.deriv(u)[0]) ** 2
    pts = psi.odd_breakpoints(0, 4.0)
    return iquad(integrand, psi.a, psi.b, pts) / (2 * math.pi)


def energy_diff_f(N, fP1, fS, alpha, Delta):
    def integrand(u):
        d = float(fS(u)[0]) - float(fP1(u)[0])
        dd = float(fS.evald(u)[0]) - float(fP1.deriv(u)[0])
        return kappa(N, u, alpha, Delta) * (d / 2.0 - u * dd) ** 2
    pts = set(float(x) for x in fP1.x) | fS.odd_breakpoints(0, 4.0)
    return iquad(integrand, fS.a, fS.b, pts) / (2 * math.pi)


def energy_diff_g(N, psiP1, psiS, alpha, Delta):
    def integrand(u):
        dp = float(psiS.evald(u)[0]) - float(psiP1.deriv(u)[0])
        return kappa(N, u, alpha, Delta) * u ** 3 * dp ** 2
    pts = set(float(x) for x in psiP1.x) | psiS.odd_breakpoints(0, 4.0)
    return iquad(integrand, psiS.a, psiS.b, pts) / (2 * math.pi)


# ----------------------------------------------------------------------------
# 6. 主检查
# ----------------------------------------------------------------------------
def main():
    out = {}
    print("=" * 78)
    print("rig3/checks.py : 延拓定理(rig3 Thm 5.1)所用引理的数值自检")
    print("=" * 78)

    print("\n[A] rig2 认证对 rig2/data/pair_bg250.npz 是否满足延拓定理的假设")
    d = np.load("rig2/data/pair_bg250.npz", allow_pickle=True)
    N2 = int(d["N"])
    nb, c, un, dv = d["nodes_bn"], d["c"], d["un"], d["d"]
    bf2, ag2, bg2 = float(d["bf"]), float(d["ag"]), float(d["bg"])
    facts = dict(
        N=N2, n_b_nodes=int(len(nb)), n_psi_nodes=int(len(un)),
        af=float(nb[0] / N2), bf=bf2, ag=ag2, bg=bg2,
        gap_ag_minus_bf=float(ag2 - bf2), two_over_N=float(2.0 / N2),
        coeff_all_finite=bool(np.isfinite(c).all() and np.isfinite(dv).all()),
        c_first_last=[float(c[0]), float(c[-1])],
        d_first_last=[float(dv[0]), float(dv[-1])],
        nodes_strict_inc=bool(np.all(np.diff(nb) > 0) and np.all(np.diff(un) > 0)),
        support_in_positive_reals=bool(nb[0] > 0 and un[0] > 0),
        support_separation=bool(bf2 < ag2),
    )
    print(json.dumps(facts, indent=1))
    out["A"] = facts

    N = 2986
    alpha = 1.0 / math.log(N)
    beta, Delta = 0.125, 0.125 - 1.0 / math.log(N)
    Lam = sieve_lambda(30000)
    f_p1 = P1([0.05, 0.07, 0.10, 0.13, 0.15], [0.0, 0.6, 1.0, 0.35, 0.0], "f")
    psi_p1 = P1([0.16, 0.20, 0.50, 1.00, 1.40, 1.70, 1.85],
                [0.0, 1.0, 0.8, 0.6, 0.7, 0.2, 0.0], "psi")
    g_p1 = SqrtTimesP1(psi_p1.x, psi_p1.v, "g")
    print(f"\n玩具对: N={N}, alpha={alpha:.6f}, beta={beta}, Delta={Delta:.3e}")
    print(f"  supp f=[{f_p1.a},{f_p1.b}] (P1), a_g={g_p1.a}, b_g={g_p1.b},"
          f" b_f+b_g={f_p1.b + g_p1.b} (整数 => 光滑逼近 Kmax 跳变)")
    print(f"  L_+={math.ceil(g_p1.b - f_p1.a) - 1}, L_-=Kmax={math.ceil(f_p1.b + g_p1.b) - 1}")

    ar0, mo0, R0 = rhs(N, f_p1, g_p1, Lam)
    Ef0 = energy_f(N, f_p1, alpha, Delta)
    Eg0 = energy_psi(N, psi_p1, alpha, Delta)
    print(f"  RHS(P1) = {R0:+.15e}  (arith {ar0:+.15e}, model {mo0:+.15e})")
    print(f"  ||v_f||^2 = {Ef0:.15e},  ||v_g||^2 = {Eg0:.15e}")
    out["toy_P1"] = dict(N=N, RHS=R0, arith=ar0, model=mo0, normf2=Ef0, normg2=Eg0)

    print("\n[B] 同一连续 P1 函数加密网格后 RHS / 能量是否不变 (点值约定的内在性)")
    f_ref = f_p1.refine().refine()
    psi_ref = psi_p1.refine().refine()
    g_ref = SqrtTimesP1(psi_ref.x, psi_ref.v, "g_ref")
    ar1, mo1, R1 = rhs(N, f_ref, g_ref, Lam)
    Ef1 = energy_f(N, f_ref, alpha, Delta)
    Eg1 = energy_psi(N, psi_ref, alpha, Delta)
    tab = dict(RHS_coarse=R0, RHS_refined=R1, RHS_reldiff=abs(R1 - R0) / abs(R0),
               normf2_coarse=Ef0, normf2_refined=Ef1, normf2_reldiff=Ef1 / Ef0 - 1.0,
               normg2_coarse=Eg0, normg2_refined=Eg1, normg2_reldiff=Eg1 / Eg0 - 1.0)
    print(json.dumps(tab, indent=1))
    out["B"] = tab

    print("\n[B'] 饱和性: L0,K0 放宽后 RHS 是否不变")
    sat = []
    for (L0, K0) in [(2, 2), (3, 3), (6, 6), (8, 8)]:
        RR = rhs(N, f_p1, g_p1, Lam, L0=L0, K0=K0)[2]
        sat.append(dict(L0=L0, K0=K0, RHS=RR, diff=RR - R0))
        print(f"  L0={L0},K0={K0}: RHS={RR:+.15e}  diff={RR - R0:+.3e}")
    out["Bp"] = sat

    print("\n[C] 磨光逼近: RHS_d -> RHS_0, 能量差 -> 0 (预期速率 ~ delta^{1/2})")
    rows = []
    for delta in [4e-3, 2e-3, 1e-3, 5e-4]:
        fS = SmoothApprox(f_p1, delta)
        gS = SmoothG(psi_p1, delta)
        sep = (f_p1.b + delta) < (psi_p1.a - delta)
        ar, mo, R = rhs(N, fS, gS, Lam)
        dEf = energy_diff_f(N, f_p1, fS, alpha, Delta)
        dEg = energy_diff_g(N, psi_p1, gS.psi, alpha, Delta)
        row = dict(delta=delta, sep=bool(sep), RHS=R, dRHS=R - R0,
                   dnorm_f=math.sqrt(max(dEf, 0.0)),
                   dnorm_g=math.sqrt(max(dEg, 0.0)),
                   norm_f=math.sqrt(energy_f(N, fS, alpha, Delta)),
                   norm_g=math.sqrt(energy_psi(N, gS.psi, alpha, Delta)))
        rows.append(row)
        print(f"  delta={delta:.1e}: |dRHS|={abs(row['dRHS']):.3e}  "
              f"||v_fd-v_f||={row['dnorm_f']:.3e}  ||v_gd-v_g||={row['dnorm_g']:.3e}  "
              f"sep={sep}")
    dlt = np.array([r["delta"] for r in rows])
    slopes = {}
    for key in ["dRHS", "dnorm_f", "dnorm_g"]:
        y = np.array([abs(r[key]) for r in rows])
        slopes[key] = float(np.polyfit(np.log(dlt), np.log(y), 1)[0])
        print(f"   斜率 dlog|{key}|/dlog(delta) = {slopes[key]:.3f}")
    out["C"] = dict(rows=rows, slopes=slopes)

    print("\n[D] 反例: 有跳跃的函数 Riesz 能量按 1/h 发散 => v_f notin H_N")

    def smooth_step(u0, h):
        xg, wg = leggauss(80)

        def f(u):
            u = np.atleast_1d(np.asarray(u, float))
            s = np.clip((u - u0) / h, 0.0, 1.0)
            out = s.copy()
            out[s >= 1] = 1.0
            out[s <= 0] = 0.0
            mid = (s > 0) & (s < 1)
            if np.any(mid):
                ss = s[mid]
                vals = np.array([float(np.dot(0.5 * si * wg, _bump(0.5 * si * xg + 0.5 * si)))
                                 for si in ss]) / _RHO_NORM
                out[mid] = vals
            return out

        def fd(u):
            u = np.atleast_1d(np.asarray(u, float))
            s = np.clip((u - u0) / h, 0.0, 1.0)
            return np.where((s > 0) & (s < 1), _bump(s) / (_RHO_NORM * h), 0.0)

        return f, fd

    jump = []
    for h in [1e-1, 3e-2, 1e-2, 3e-3]:
        fup, fud = smooth_step(1.0, h)
        fdn, fdd = smooth_step(1.5, h)

        def f(u):
            u = np.atleast_1d(np.asarray(u, float))
            return fup(u) * (1.0 - fdn(u))

        def fd_(u):
            u = np.atleast_1d(np.asarray(u, float))
            return fud(u) * (1.0 - fdn(u)) - fup(u) * fdd(u)

        E = iquad(lambda u: kappa(N, u, alpha, Delta) * (float(f(u)[0]) / 2.0 - u * float(fd_(u)[0])) ** 2,
                  0.5, 2.0, [0.98, 1.02, 1.48, 1.52]) / (2 * math.pi)
        jump.append(dict(h=h, energy=E, h_times_energy=h * E))
        print(f"  h={h:.1e}: ||v_f||^2={E:.4e}   h*||v_f||^2={h * E:.6f}")
    out["D"] = jump

    with open("rig3/checks_result.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)
    print("\n=> 结果写入 rig3/checks_result.json")
    print("=" * 78)


if __name__ == "__main__":
    main()
