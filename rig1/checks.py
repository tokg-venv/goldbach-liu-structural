
# -*- coding: utf-8 -*-
"""
rig1/checks.py -- 对 rig1/report.md 中"可机械验证"的全部断言的独立数值核对。
不构造 T_N、不调用任何项目管线：只用 (i) 整数 Lambda 筛法、(ii) 一维求积、
(iii) Euler 乘积。目的是让"没读过 h5 的人"能逐条复核证明里的组合/符号/范围。

检查项：
  C1  Psi_P 的双和 与 显式 l-和 一致（验证 L_+, L_- 的显式范围与正负号结构）
  C2  l > L_+ 或 l > L_- 的项恒为零（验证范围是"饱和"的，不是人为截断）
  C3  D 项：支撑分离 => 0；支撑相交 => 非零（验证确切条件）
  C4  int J = 0（无条件；含支撑相交的情形），J(k) 的支撑与零值，J(k)!=0 for k>=2 的例子
  C5  S_N(w) = S(N) zeta(w) P_N(w) 与 Dirichlet 级数 sum_k S(kN) k^{-w} 一致
  C6  三个 Beta 恒等式在复参数下的数值验证
"""
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 30

# ---------------------------------------------------------------- Lambda 筛
def sieve_lambda(nmax):
    Lam = np.zeros(nmax + 1)
    is_comp = np.zeros(nmax + 1, dtype=bool)
    for p in range(2, nmax + 1):
        if is_comp[p]:
            continue
        # p 是素数
        is_comp[p * p:: p] = True if p * p <= nmax else is_comp[p * p:: p]
        q = p
        while q <= nmax:
            Lam[q] = math.log(p)
            q *= p
    return Lam

# ---------------------------------------------------------------- 光滑 bump
def bump(t):
    """C^inf bump，支撑 (-1,1)，峰值在 0。"""
    a = abs(t)
    if a >= 1.0:
        return 0.0
    return math.exp(-1.0 / (1.0 - t * t))

def make_bump(a, b):
    """返回 f(u)=bump((2u-a-b)/(b-a))，supp f = [a,b]。"""
    h = 0.5 * (b - a)
    c = 0.5 * (a + b)
    return lambda u: bump((u - c) / h)

def d_bump(t):
    a = abs(t)
    if a >= 1.0:
        return 0.0
    return math.exp(-1.0 / (1.0 - t * t)) * (-2.0 * t / (1.0 - t * t) ** 2)

def make_dbump(a, b):
    h = 0.5 * (b - a); c = 0.5 * (a + b)
    return lambda u: d_bump((u - c) / h) / h

# ---------------------------------------------------------------- C1/C2: Psi_P
def ThetaP_direct(N, Lam, f, g, af, bf, ag, bg):
    """Psi_P = (1/N) sum_{m,n} Lambda(m)Lambda(n) f(m/N)g(n/N)(1_{m=n} - 1_{m=-n})"""
    ms = [m for m in range(max(2, int(math.ceil(af * N))), int(math.floor(bf * N)) + 1)
          if Lam[m] > 0 and math.gcd(m, N) == 1]
    ns = [n for n in range(max(2, int(math.ceil(ag * N))), int(math.floor(bg * N)) + 1)
          if Lam[n] > 0 and math.gcd(n, N) == 1]
    tot = 0.0
    for m in ms:
        for n in ns:
            d = 0
            if (m - n) % N == 0:
                d += 1
            if (m + n) % N == 0:
                d -= 1
            if d:
                tot += d * Lam[m] * Lam[n] * f(m / N) * g(n / N)
    return tot / N

def ThetaP_ell(N, Lam, f, g, af, bf, ag, bg, Lplus=None, Lminus=None, extra=4):
    """显式 l-和。Lplus/Lminus=None 时自动取极大范围（=支撑导出上界 + extra）以做饱和性检验。"""
    Lp_auto = int(math.ceil(bg - af)) - 1
    Lm_auto = int(math.ceil(bf + bg)) - 1
    Lp = (Lp_auto + extra) if Lplus is None else Lplus
    Lm = (Lm_auto + extra) if Lminus is None else Lminus
    tot = 0.0
    for m in range(max(2, int(math.ceil(af * N))), int(math.floor(bf * N)) + 1):
        if Lam[m] <= 0 or math.gcd(m, N) != 1:
            continue
        inner = 0.0
        for l in range(1, Lp + 1):
            n = m + l * N
            if n <= len(Lam) - 1:
                inner += Lam[n] * g(n / N)
        for l in range(1, Lm + 1):
            n = l * N - m
            if n >= 1 and n <= len(Lam) - 1:
                inner -= Lam[n] * g(n / N)
        tot += Lam[m] * f(m / N) * inner
    return tot / N

def ThetaP_ell_ranged(N, Lam, f, g, af, bf, ag, bg):
    """只用精确开区间判据 l in (ag-bf, bg-af) / l in (af+ag, bf+bg) 的版本。"""
    Lp = max(0, int(math.ceil(bg - af)) - 1)
    Lm = max(0, int(math.ceil(bf + bg)) - 1)
    return ThetaP_ell(N, Lam, f, g, af, bf, ag, bg, Lplus=Lp, Lminus=Lm), Lp, Lm

# ---------------------------------------------------------------- C3: D 项
def ThetaD_direct(N, Lam, f, g, lo, hi):
    tot = 0.0
    for n in range(max(2, int(math.ceil(lo * N))), int(math.floor(hi * N)) + 1):
        if math.gcd(n, N) != 1:
            continue
        tot += Lam[n] ** 2 * f(n / N) * g(n / N)
    return tot / N

# ---------------------------------------------------------------- C4: J
def Jval(y, f, g, af, bf, ag, bg, nq=400):
    """J(y) = int_0^inf [f(u)g(u+y) + g(u)f(u+y) - f(u)g(y-u)]du，区间 [-1,1] Gauss-Legendre。"""
    tot = 0.0
    # 三项的 u-积分 都由支撑给出：f 只需 u in [af,bf]，g 只需 u in [ag,bg]
    segs = [(af, bf), (ag, bg)]
    for lo, hi in segs:
        if hi <= lo:
            continue
        x, w = np.polynomial.legendre.leggauss(nq)
        uu = 0.5 * (hi - lo) * x + 0.5 * (hi + lo)
        ww = 0.5 * (hi - lo) * w
        s = 0.0
        for u, wi in zip(uu, ww):
            s += wi * (f(u) * g(u + y) + g(u) * f(u + y) - f(u) * g(y - u))
        tot += s
    return tot

def intJ_numeric(f, g, af, bf, ag, bg, Ymax=None, nq=600):
    if Ymax is None:
        Ymax = bf + bg + 0.5
    x, w = np.polynomial.legendre.leggauss(nq)
    yy = 0.5 * Ymax * (x + 1.0)
    ww = 0.5 * Ymax * w
    return sum(wi * Jval(y, f, g, af, bf, ag, bg) for y, wi in zip(yy, ww))

# ---------------------------------------------------------------- C5: S_N
def euler_phi(n):
    res = n
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            res -= res // p
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        res -= res // m
    return res

def S_sing(kN):
    """奇异级数 S(kN)=2C2 prod_{p | kN, p>2} (p-1)/(p-2)   （正确版：先剥离所有因子 2）"""
    m = kN
    while m % 2 == 0:
        m //= 2
    val = 1.0
    p = 3
    while p * p <= m:
        if m % p == 0:
            val *= (p - 1) / (p - 2)
            while m % p == 0:
                m //= p
        p += 2
    if m > 1:
        val *= (m - 1) / (m - 2)
    C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354
    return 2.0 * C2 * val

def prodd(pred, nmax=200000):
    v = 1.0
    for p in range(3, nmax):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)) and pred(p):
            v *= (p - 1) / (p - 2)
    return v

def isprime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0: return False
        i += 2
    return True

def S_N_euler(w, N, Pmax=200000):
    """S(N) zeta(w) P_N(w),  P_N(w)=prod_{p>2,p∤N}(1+p^{-w}/(p-2))"""
    S = S_sing(N)
    zeta = float(mp.re(mp.zeta(w)))
    P = 1.0
    for p in range(3, Pmax):
        if isprime(p) and N % p:
            P *= (1.0 + p ** (-w) / (p - 2))
    return S * zeta * P

def S_N_series(w, N, Kmax=400000):
    return sum(S_sing(k * N) / k ** w for k in range(1, Kmax + 1))

# ---------------------------------------------------------------- C6: Beta
def beta_check():
    out = []
    for (s, z) in [(0.1 + 0.3j, 0.2 - 0.5j), (0.05 + 1.1j, 0.07 + 0.4j)]:
        y = mp.mpf('1.7')
        I1 = mp.quad(lambda u: u ** (-mp.mpf('0.5') - s) * (u + y) ** (-mp.mpf('0.5') - z), [0, mp.inf])
        R1 = y ** (-(s + z)) * mp.beta(mp.mpf('0.5') - s, s + z)
        I2 = mp.quad(lambda u: u ** (-mp.mpf('0.5') - z) * (u + y) ** (-mp.mpf('0.5') - s), [0, mp.inf])
        R2 = y ** (-(s + z)) * mp.beta(mp.mpf('0.5') - z, s + z)
        I3 = mp.quad(lambda u: u ** (-mp.mpf('0.5') - s) * (y - u) ** (-mp.mpf('0.5') - z), [0, y])
        R3 = y ** (-(s + z)) * mp.beta(mp.mpf('0.5') - s, mp.mpf('0.5') - z)
        out.append((abs(I1 - R1) / abs(R1), abs(I2 - R2) / abs(R2), abs(I3 - R3) / abs(R3)))
    return out

# ---------------------------------------------------------------- C7: (4.10)
def Phi_tilde(w_fun, a, b, s, nq=400):
    """tilde Phi(s) = int_a^b w(u) u^{s-1/2} du  (标量或向量 s)"""
    x, wgt = np.polynomial.legendre.leggauss(nq)
    uu = 0.5 * (b - a) * x + 0.5 * (b + a)
    ww = 0.5 * (b - a) * wgt
    fu = np.array([w_fun(float(u)) for u in uu])
    V = ww * fu
    ss = np.atleast_1d(np.asarray(s, dtype=complex))
    E = np.exp(np.outer(ss - 0.5, np.log(uu)))
    out = E @ V
    return out if np.ndim(s) else complex(out[0])

def Kminus(s, z):
    """K_-(s,z) = B(1/2-s,s+z)+B(1/2-z,s+z)-B(1/2-s,1/2-z)"""
    return (mp.beta(mp.mpf('0.5') - s, s + z) + mp.beta(mp.mpf('0.5') - z, s + z)
            - mp.beta(mp.mpf('0.5') - s, mp.mpf('0.5') - z))

def Jtilde_by_formula(w, f, g, af, bf, ag, bg, sigma=0.10, T=20.0, per=16):
    """(1/2pi i) int_(sigma) Phi_f(s) Phi_g(w-s) K_-(s,w-s) ds ,  s=sigma+it
       复化 Gauss-Legendre（每单位区间 per 点）：被积含 Gamma 相位 ~ t log|t| 的快振荡。"""
    mp.mp.dps = 20
    x, wgt = np.polynomial.legendre.leggauss(per)
    tt = np.concatenate([0.5 * (x + 1.0) + k for k in np.arange(int(-T), int(T))])
    ww = np.tile(0.5 * wgt, int(2 * T))
    ss = sigma + 1j * tt
    zz = w - ss
    Pf = Phi_tilde(f, af, bf, ss)
    Pg = Phi_tilde(g, ag, bg, zz)
    tot = 0j
    for n in range(len(tt)):
        s = mp.mpf(sigma) + 1j * mp.mpf(float(tt[n]))
        z = w - s
        tot += ww[n] * Pf[n] * Pg[n] * Kminus(s, z)
    return tot / (2 * math.pi)   # (1/2pi i)*i*dt = (1/2pi) dt

def Jtilde_direct(w, f, g, af, bf, ag, bg, nqy=400, nqu=300):
    """int_0^inf J(y) y^{w-1} dy ，J 由定义（两次一维求积）"""
    Ymax = bf + bg + 0.2
    x, wgt = np.polynomial.legendre.leggauss(nqy)
    yy = 0.5 * Ymax * (x + 1.0)
    ww = 0.5 * Ymax * wgt
    tot = 0j
    for y, wi in zip(yy, ww):
        if y <= 1e-14:
            continue
        tot += wi * Jval(y, f, g, af, bf, ag, bg, nq=nqu) * complex(y) ** (w - 1.0)
    return tot

# ================================================================ main
def main():
    print("=" * 78)
    print("C0  sieve sanity: Lambda(2)=%.10f Lambda(4)=%.10f Lambda(6)=%.3f Lambda(9)=%.10f"
          % (sieve_lambda(100)[2], sieve_lambda(100)[4], sieve_lambda(100)[6], sieve_lambda(100)[9]))
    print("    log2 = %.10f  log3 = %.10f" % (math.log(2), math.log(3)))

    for (N, af, bf, ag, bg) in [(194, 0.03, 0.20, 0.30, 2.60),
                                (194, 0.03, 0.20, 1.20, 2.70),
                                (30030, 0.03, 0.20, 0.30, 2.60)]:
        nmax = int(math.floor(bg * N)) + 60
        Lam = sieve_lambda(nmax)
        f = make_bump(af, bf); g = make_bump(ag, bg)
        print("-" * 78)
        print("配置 N=%d, supp f=(%g,%g), supp g=(%g,%g): b_f+b_g=%.3f, a_g-b_f=%.3f"
              % (N, af, bf, ag, bg, bf + bg, ag - bf))
        Lp = max(0, int(math.ceil(bg - af)) - 1)
        Lm = max(0, int(math.ceil(bf + bg)) - 1)
        print("  显式范围: L_+ = %d (=ceil(b_g-a_f)-1), L_- = %d (=ceil(b_f+b_g)-1), K_max = %d"
              % (Lp, Lm, Lm))
        # C1
        d = ThetaP_direct(N, Lam, f, g, af, bf, ag, bg)
        e, Lp2, Lm2 = ThetaP_ell_ranged(N, Lam, f, g, af, bf, ag, bg)
        print("  C1  Theta_P 双和 = %.18e ；显式 l-和 = %.18e ；相对差 = %.3e"
              % (d, e, abs(d - e) / max(abs(d), 1e-300)))
        # C2 saturation
        e_extra = ThetaP_ell(N, Lam, f, g, af, bf, ag, bg)  # 上界 +4
        print("  C2  把 l 上界放宽 4 后 = %.18e ；差 = %.3e （应=0：范围饱和）"
              % (e_extra, abs(e_extra - e)))
        # breakdown by l class
        for sgn in (+1, -1):
            parts = []
            for l in range(1, Lm + 3):
                tot = 0.0
                for m in range(max(2, int(math.ceil(af * N))), int(math.floor(bf * N)) + 1):
                    if Lam[m] <= 0 or math.gcd(m, N) != 1:
                        continue
                    if sgn > 0:
                        n = m + l * N
                        if n <= nmax:
                            tot += Lam[m] * f(m / N) * Lam[n] * g(n / N)
                    else:
                        n = l * N - m
                        if 1 <= n <= nmax:
                            tot -= Lam[m] * f(m / N) * Lam[n] * g(n / N)
                parts.append(tot / N)
            print("      l-class %s: " % ("+" if sgn > 0 else "-") +
                  ", ".join("l=%d:%.4e" % (l + 1, v) for l, v in enumerate(parts)))
        # C3
        if bf < ag:
            z = ThetaD_direct(N, Lam, f, g, 0, bg)
            print("  C3  支撑分离: Theta_D = %.18e （应=0）" % z)
        # C4
        print("  C4  int_0^inf J = %.6e （应=0）；J(1)=%.6e J(2)=%.6e J(3)=%.6e J(4)=%.6e"
              % (intJ_numeric(f, g, af, bf, ag, bg), Jval(1, f, g, af, bf, ag, bg),
                 Jval(2, f, g, af, bf, ag, bg), Jval(3, f, g, af, bf, ag, bg),
                 Jval(4, f, g, af, bf, ag, bg)))

    print("-" * 78)
    print("C3' 支撑相交时的 D 项（f,g 都在 (0.30,0.80)）")
    N = 194; nmax = 400; Lam = sieve_lambda(nmax)
    af, bf, ag, bg = 0.30, 0.80, 0.50, 1.20
    f = make_bump(af, bf); g = make_bump(ag, bg)
    print("   Theta_D = %.12e （非零：分离条件 b_f<a_g 失效）"
          % ThetaD_direct(N, Lam, f, g, 0.0, bg))
    print("   int_0^inf J = %.6e （仍=0：int J=0 无条件）"
          % intJ_numeric(f, g, af, bf, ag, bg))

    print("-" * 78)
    print("C5  奇异级数：Dirichlet 级数 vs Euler 乘积")
    for N in (6, 194, 30030):
        for w in (2.0, 1.5):
            # Euler 乘积的素数截断带来的误差不可忽略（w=1.5 时 ~P^-0.5），只作结构检验
            ser = S_N_series(w, N, Kmax=60000)
            eul = S_N_euler(w, N, Pmax=200000)
            print("   N=%6d w=%.1f : sum_{k<=6e4} = %.12f ; S(N)zeta(w)P_N(w) = %.12f ; rel = %.2e"
                  % (N, w, ser, eul, abs(ser - eul) / abs(eul)))
    print("   S_sing(6)=%.12f (应 2C2*2=%.12f)" % (S_sing(6), 2 * 0.6601618158468695739278121100145557784326233602847334133194484233354 * 2))
    print("   S_sing(30030) 需含 p=13: 2C2*(2/1)*(4/3)*(6/5)*(10/9)*(12/11) = %.12f"
          % (2 * 0.6601618158468695739278121100145557784326233602847334133194484233354 * 2 * (4/3) * (6/5) * (10/9) * (12/11)))

    print("-" * 78)
    print("C7  Mellin 归约 (4.10)：J~(w) 直接 vs 双围道-beta 表示")
    N = 194; nmax = int(2.6 * N) + 60; Lam = sieve_lambda(nmax)
    af, bf, ag, bg = 0.03, 0.20, 0.30, 2.60
    f = make_bump(af, bf); g = make_bump(ag, bg)
    for w in (0.5, 0.9 + 0.4j):
        d_ = Jtilde_direct(complex(w), f, g, af, bf, ag, bg)
        fm = Jtilde_by_formula(complex(w), f, g, af, bf, ag, bg, sigma=0.10, T=20.0)
        print("   w=%-12s direct=%.12e%+.12ei  formula=%.12e%+.12ei  rel=%.2e"
              % (w, d_.real, d_.imag, fm.real, fm.imag, abs(d_ - fm) / abs(d_)))

    print("-" * 78)
    print("C8  S_N 的极点结构：Res_{w=1} S_N(w) = S(N) P_N(1) = N/phi(N)")
    for N in (6, 194, 30030):
        S = S_sing(N)
        Pone = 1.0
        for p in range(3, 200000):
            if isprime(p) and N % p:
                Pone *= (1.0 + 1.0 / (p * (p - 2)))
        phi = euler_phi(N)
        print("   N=%6d: S(N)*P_N(1) = %.10f ; N/phi(N) = %.10f ; rel = %.2e"
              % (N, S * Pone, N / phi, abs(S * Pone - N / phi) / (N / phi)))

    print("-" * 78)
    print("C6  Beta 恒等式（复参数）")
    for i, t in enumerate(beta_check()):
        print("   组%d: rel err (4.12a)=%.2e (4.12b)=%.2e (4.12c)=%.2e" % (i + 1, *t))

    print("=" * 78)

if __name__ == "__main__":
    main()
