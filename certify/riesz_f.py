"""certify/riesz_f.py -- explicit Riesz vector v_f for an ARBITRARY compactly supported f,
following Hexagon 2611.00788 (with the corrected reading Phi_f(u)=sqrt(u) f(u)).

Framework (Li-Liu Lemma 5.2 / route-a report, independently re-derived):
  H^2(S) = { U_H psi }, (U_H psi)(s) = (1/sqrt(2pi)) Int psi(tau) e^{s tau} dtau,
  w_H(tau) = e^{2 alpha tau} + e^{2 beta tau},  ||h||^2 = Int |psi|^2 w_H dtau.
  ell_f(h) = (1/2pi i) Int_(sigma) N^s (1+s) tildePhi_f(s) h(s) ds,
  Phi_f(u) = sqrt(u) f(u),  V_f(u) = Phi_f(u) - u Phi_f'(u) = sqrt(u)(f/2 - u f'),
  tildeV_f(s) = (1+s) tildePhi_f(s), and Mellin inversion gives
  ell_f(U_H psi) = (1/sqrt(2pi)) Int psi(tau) V_f(e^{-tau}/N) dtau
  =>  psi_{v_f}(tau) = V_f(e^{-tau}/N) / ( sqrt(2 pi) w_H(tau) ),
      ||v_f||^2 = (1/2pi) Int (Nu)^{2 alpha} |f/2 - u f'|^2 / (1+(Nu)^{-2(beta-alpha)}) du
                  = (1/2pi) Int |V_f(e^{-tau}/N)|^2 / w_H(tau) dtau           (Hexagon (2))

Acceptance test: <h, v_f> == ell_f(h) for several smooth h (contour integral computed
independently from the explicit formula), to ~1e-10.
"""
import numpy as np, math, os, sys

# ---------------- C^inf bump family: b on [a0,a1] (m units), f(u) = b(N u) ----------------
def bump_b(m, a0, a1):
    m = np.asarray(m, dtype=float)
    out = np.zeros_like(m)
    nz = (m > a0) & (m < a1)
    if np.any(nz):
        x = (m[nz] - a0)/(a1 - a0)
        out[nz] = np.exp(4.0 - 1.0/(x*(1.0 - x)))     # peak value 1 at x=1/2
    return out

def bump_bd(m, a0, a1):
    m = np.asarray(m, dtype=float)
    out = np.zeros_like(m)
    nz = (m > a0) & (m < a1)
    if np.any(nz):
        x = (m[nz] - a0)/(a1 - a0)
        out[nz] = bump_b(m[nz], a0, a1)*((1.0 - 2*x)/(x*x*(1.0 - x)**2))/(a1 - a0)
    return out

class FFun:
    """f(u) = b(N u), b a C^inf bump on [a0,a1] (m-units)."""
    def __init__(self, N, a0, a1, bfun=bump_b, bdfun=bump_bd):
        self.N, self.a0, self.a1 = N, a0, a1
        self.bfun, self.bdfun = bfun, bdfun
    def f(self, u):
        return self.bfun(self.N*np.asarray(u, dtype=float), self.a0, self.a1)
    def fd(self, u):
        return self.N*self.bdfun(self.N*np.asarray(u, dtype=float), self.a0, self.a1)
    def V(self, u):
        u = np.asarray(u, dtype=float)
        return np.sqrt(u)*(self.f(u)/2.0 - u*self.fd(u))
    def supp_u(self):
        return self.a0/self.N, self.a1/self.N
    def supp_tau(self, N=None):
        N = self.N if N is None else N
        lo, hi = self.supp_u()
        return -math.log(N*hi), -math.log(N*lo)   # tau = -log(N u)

class GFun:
    """g in C_c^inf(4/5,6/5), g == 1 on [9/10,11/10] (supports as in Hexagon Lemma 2.1).
       Built from C^inf transitions on [4/5,9/10] and [11/10,6/5]."""
    def __init__(self):
        self.lo0, self.lo1, self.hi0, self.hi1 = 0.8, 0.9, 1.1, 1.2
    @staticmethod
    def _step(x):   # 0->1 on [0,1], flat at both endpoints
        # Use the normalized cumulative integral of the smooth bump, so the
        # endpoint values are exactly 0 and 1 and gd represents no jump.
        from scipy.integrate import quad
        x = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
        out = np.zeros_like(x)
        for i, v in enumerate(x):
            if v <= 0.0:
                out[i] = 0.0
            elif v >= 1.0:
                out[i] = 1.0
            else:
                num = quad(lambda t: math.exp(-1.0/(t*(1.0-t))), 0.0, float(v), epsabs=1e-14, epsrel=1e-13)[0]
                den = quad(lambda t: math.exp(-1.0/(t*(1.0-t))), 0.0, 1.0, epsabs=1e-14, epsrel=1e-13)[0]
                out[i] = num/den
        return out
    @staticmethod
    def _stepd(x):
        from scipy.integrate import quad
        x = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
        den = quad(lambda t: math.exp(-1.0/(t*(1.0-t))), 0.0, 1.0, epsabs=1e-14, epsrel=1e-13)[0]
        out = np.zeros_like(x)
        nz = (x > 0) & (x < 1)
        out[nz] = np.exp(-1.0/(x[nz]*(1.0-x[nz])))/den
        return out
    def g(self, u):
        u = np.asarray(u, dtype=float); out = np.zeros_like(u)
        m1 = (u > self.lo0) & (u < self.lo1); out[m1] = self._step((u[m1]-self.lo0)/(self.lo1-self.lo0))
        m2 = (u >= self.lo1) & (u <= self.hi0); out[m2] = 1.0
        m3 = (u > self.hi0) & (u < self.hi1); out[m3] = 1.0 - self._step((u[m3]-self.hi0)/(self.hi1-self.hi0))
        return out
    def gd(self, u):
        u = np.asarray(u, dtype=float); out = np.zeros_like(u)
        m1 = (u > self.lo0) & (u < self.lo1); out[m1] = self._stepd((u[m1]-self.lo0)/(self.lo1-self.lo0))/(self.lo1-self.lo0)
        m3 = (u > self.hi0) & (u < self.hi1); out[m3] = -self._stepd((u[m3]-self.hi0)/(self.hi1-self.hi0))/(self.hi1-self.hi0)
        return out
    def supp_u(self):
        return self.lo0, self.hi1
    def f(self, u):
        return self.g(u)
    def fd(self, u):
        return self.gd(u)
    def V(self, u):
        u = np.asarray(u, dtype=float)
        return np.sqrt(u)*(self.g(u)/2.0 - u*self.gd(u))
    def supp_tau(self, N):
        lo, hi = self.supp_u()
        return -math.log(N*hi), -math.log(N*lo)

# ---------------- Riesz vector for arbitrary f ----------------
def psi_v(F, tau, N, alpha, beta=0.125):
    """psi_{v_f}(tau) = V_f(e^{-tau}/N)/(sqrt(2pi) w_H(tau));  F has .V(u)."""
    tau = np.asarray(tau, dtype=float)
    u = np.exp(-tau)/N
    w = np.exp(2*alpha*tau) + np.exp(2*beta*tau)
    return F.V(u)/(math.sqrt(2*math.pi)*w)

def v_fun(F, s, N, alpha, beta=0.125, ngl=400):
    """v_f(s) = (1/sqrt(2pi)) Int psi_v(tau) e^{s tau} dtau (GL quadrature on the tau-support)."""
    s = np.atleast_1d(np.asarray(s, dtype=np.complex128))
    tmin, tmax = F.supp_tau(N)
    x, wq = np.polynomial.legendre.leggauss(ngl)
    tau = 0.5*(tmax-tmin)*x + 0.5*(tmax+tmin)
    wt  = 0.5*(tmax-tmin)*wq
    p = psi_v(F, tau, N, alpha, beta)
    coef = wt*p/math.sqrt(2*math.pi)
    return np.exp(s[:,None]*tau[None,:]) @ coef

def norm_formula(F, N, alpha, beta=0.125, ngl=600):
    """Hexagon (2): ||v_f||^2 = (1/2pi) Int (Nu)^{2a}|f/2-uf'|^2/(1+(Nu)^{-2(b-a)}) du  (in v=log u)."""
    tmin, tmax = F.supp_tau(N)
    vlo, vhi = math.log(F.supp_u()[0]), math.log(F.supp_u()[1])   # v = log u
    x, wq = np.polynomial.legendre.leggauss(ngl)
    vv = 0.5*(vhi-vlo)*x + 0.5*(vhi+vlo)
    wt = 0.5*(vhi-vlo)*wq
    u = np.exp(vv)
    integ = u*(N*u)**(2*alpha)*(F.f(u)/2.0 - u*F.fd(u))**2/(1.0 + (N*u)**(-2*(beta-alpha)))
    return float(np.sum(wt*integ)/(2*math.pi))

def norm_tau(F, N, alpha, beta=0.125, ngl=600):
    """||v_f||^2 = (1/2pi) Int |V_f(e^{-tau}/N)|^2 / w_H dtau."""
    tmin, tmax = F.supp_tau(N)
    x, wq = np.polynomial.legendre.leggauss(ngl)
    tau = 0.5*(tmax-tmin)*x + 0.5*(tmax+tmin)
    wt = 0.5*(tmax-tmin)*wq
    u = np.exp(-tau)/N
    w = np.exp(2*alpha*tau)+np.exp(2*beta*tau)
    return float(np.sum(wt*F.V(u)**2/w)/(2*math.pi))

def ell_f_gauss(F, tau0, sig, N, alpha, beta=0.125, sigma=0.09, T=None, nt=8001, ngl=400):
    """ell_f(h) for h = U_H psi_h with psi_h(tau) = exp(-((tau-tau0)/sig)^2), computed by a
       GENUINE vertical contour integral.  Analytic h(s) = (sig/sqrt(2)) exp(s tau0 + s^2 sig^2/4)
       (valid for the Gaussian; no quadrature error in h)."""
    if T is None:
        T = min(600.0, max(20.0, 12.0/sig))
    ts = np.linspace(-T, T, nt)
    s = sigma + 1j*ts
    h = (sig/math.sqrt(2.0))*np.exp(s*tau0 + s*s*sig*sig/4.0)
    vlo, vhi = math.log(F.supp_u()[0]), math.log(F.supp_u()[1])
    xg, wg = np.polynomial.legendre.leggauss(ngl)
    vv = 0.5*(vhi-vlo)*xg + 0.5*(vhi+vlo)
    wv = 0.5*(vhi-vlo)*wg
    u = np.exp(vv)
    Phi = np.sqrt(u)*F.f(u)
    tp = np.exp(s[:,None]*vv[None,:]) @ (wv*Phi)
    integrand = N**s*tp*(1.0+s)*h
    return float(np.real(np.trapezoid(integrand, ts)/(2*math.pi)))

def inner_gauss(F, tau0, sig, N, alpha, beta=0.125, ngl=600):
    """<h, v_f> = (1/sqrt(2pi)) Int psi_h(tau) V_f(e^{-tau}/N) dtau   (uses psi_v*w_H = V/sqrt(2pi))."""
    tmin, tmax = F.supp_tau(N)
    x, wq = np.polynomial.legendre.leggauss(ngl)
    tau = 0.5*(tmax-tmin)*x + 0.5*(tmax+tmin)
    wt = 0.5*(tmax-tmin)*wq
    u = np.exp(-tau)/N
    psih = np.exp(-((tau-tau0)/sig)**2)
    return float(np.sum(wt*psih*F.V(u))/math.sqrt(2*math.pi))

# ---------------- arithmetic ----------------
def Lam(n):
    n = int(n)
    if n < 2: return 0.0
    m, q, e = n, 2, 0
    while q*q <= m:
        if m % q == 0:
            while m % q == 0: m //= q; e += 1
            break
        q += 1
    if e == 0: return math.log(n)
    if m == 1: return math.log(q)
    return 0.0

def B_N(N, Ffun_or_b):
    tot = 0.0
    for m in range(1, N):
        if math.gcd(m, N) != 1: continue
        bm = float(Ffun_or_b(m))
        if bm == 0.0: continue
        tot += Lam(m)*bm*(Lam(N-m) - Lam(N+m))
    return tot

def B_N_F(N, F):
    """B_N(b) with b(m)=f(m/N), f from an FFun."""
    return B_N(N, lambda m: F.f(np.array([m/N], dtype=float))[0])

if __name__ == "__main__":
    N = 194; alpha = 0.06; beta = 0.125
    print("=== check 1: norm formula (2) vs tau-formula, arbitrary f ===")
    F1 = FFun(N, 6.0, 12.0)
    print("  f supported m in [6,12] (tau supp %.4f..%.4f)" % F1.supp_tau(N))
    print("  ||v_f||^2 (2)   =", "%.12f" % norm_formula(F1, N, alpha, beta))
    print("  ||v_f||^2 (tau) =", "%.12f" % norm_tau(F1, N, alpha, beta))
    G = GFun()
    print("  ||v_g||^2 (2)   =", "%.12f" % norm_formula(G, N, alpha, beta))
    print("  ||v_g||^2 (tau) =", "%.12f" % norm_tau(G, N, alpha, beta))
    print()
    print("=== check 2: Riesz property ell_f(h) == <h, v_f>  (acceptance gate) ===")
    tmin, tmax = F1.supp_tau(N); tau0 = 0.5*(tmin+tmax)
    for (name, c0, sg) in [("gauss (tau0, w=0.05)", tau0, 0.05),
                           ("gauss (tau0, w=0.20)", tau0, 0.20),
                           ("gauss (tau0, w=0.60)", tau0, 0.60),
                           ("gauss (tau0-2, w=0.30)", tau0-2.0, 0.30),
                           ("gauss (tau0+3, w=0.50)", tau0+3.0, 0.50)]:
        lhs = ell_f_gauss(F1, c0, sg, N, alpha, beta)
        rhs = inner_gauss(F1, c0, sg, N, alpha, beta)
        print("  %-26s ell_f=%+.10e  <h,v_f>=%+.10e  rel.diff=%.2e" % (name, lhs, rhs, abs(lhs-rhs)/abs(rhs)))
    print()
    print("=== check 3: B_N(b) for a few bumps (N=194) ===")
    for (a0,a1) in [(6.0,12.0),(3.0,10.0),(1.5,15.0),(13.0,14.0),(9.0,28.0)]:
        Fb = FFun(N, a0, a1)
        print("  b on [%4.1f,%4.1f]: B_N=%+.8f  ||v_f||^2=%.8f" % (a0,a1,B_N_F(N,Fb), norm_formula(Fb,N,alpha,beta)))