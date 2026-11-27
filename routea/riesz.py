"""
routea/riesz.py -- explicit Riesz vector v_N of the Li-Liu functional ell_N on the strip Hardy space H^2(S).

Key facts used (paper Lemma 5.2 / Prop 7.4):
  H^2(S) = { U_H psi :  psi in L^2(R, w_H dtau) },   (U_H psi)(s) = (1/sqrt(2pi)) Int psi(tau) e^{s tau} dtau,
  w_H(tau) = e^{2 alpha tau} + e^{2 beta tau},        ||h||^2 = Int |psi|^2 w_H dtau   (isometry).
  ell_N(h) = (1/2pi i) Int_(sigma) N^s \tildePhi(s)(1+s) h(s) ds,  alpha < sigma < 1/9.
Writing \tildePhi for the Mellin transform of Phi(u)=sqrt(u) phi(u), V(u) = Phi(u)-u Phi'(u) satisfies
  \tilde V(s) = (1+s)\tildePhi(s), and Mellin inversion gives
  ell_N(U_H psi) = (1/sqrt(2pi)) Int psi(tau) V(e^{-tau}/N) dtau.
Hence the Riesz vector is EXPLICIT:
  psi_v(tau) = V(e^{-tau}/N) / ( sqrt(2 pi) w_H(tau) ),
supported on tau in [-log(2N/3), -log(N/3)], and
  Q_N = ||v_N||^2 = (1/2pi) Int |V(e^{-tau}/N)|^2 / w_H(tau) dtau.
"""
import numpy as np, math, os, sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import ll_core as L

# ---------------- weight phi (symmetric, support [1/3,2/3]) ----------------
def phi(u, kind="sin4"):
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    m = (u > 1.0/3) & (u < 2.0/3)
    if kind == "sin2":
        out[m] = np.sin(3*np.pi*u[m])**2
    elif kind == "sin4":
        out[m] = np.sin(3*np.pi*u[m])**4
    elif kind == "plateau":
        v = 6*u[m]-3; a = 1-v*v
        out[m] = np.exp(-0.05/a**2)
    elif kind == "bump":
        v = 6*u[m]-3
        out[m] = np.exp(1.0-1.0/(1-v*v))
    elif kind.startswith("sin") and kind[3:].isdigit():
        mm = int(kind[3:])
        out[m] = np.sin(3*np.pi*u[m])**mm
    else:
        raise ValueError(kind)
    return out

def phi_d(u, kind="sin4"):
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    m = (u > 1.0/3) & (u < 2.0/3)
    if kind == "sin2":
        out[m] = 3*np.pi*np.sin(6*np.pi*u[m])
    elif kind == "sin4":
        out[m] = 12*np.pi*np.sin(3*np.pi*u[m])**3*np.cos(3*np.pi*u[m])
    elif kind == "plateau":
        v = 6*u[m]-3; a = 1-v*v
        out[m] = -24*0.05*v*np.exp(-0.05/a**2)/a**3
    elif kind == "bump":
        v = 6*u[m]-3
        out[m] = 6.0*(-2*v/(1-v*v)**2)*np.exp(1.0-1.0/(1-v*v))
    elif kind.startswith("sin") and kind[3:].isdigit():
        mm = int(kind[3:]); s3 = np.sin(3*np.pi*u[m])
        out[m] = mm*3*np.pi*s3**(mm-1)*np.cos(3*np.pi*u[m])
    else:
        raise ValueError(kind)
    return out

def c_phi(kind="sin4"):
    """c_phi = Int_0^1 phi^2 du (support [1/3,2/3])."""
    x, wq = np.polynomial.legendre.leggauss(200)
    uu = 0.5 + x/6.0
    return float(np.sum(wq*phi(uu, kind)**2)/6.0)

def Phi(u, kind="sin4"):
    return np.sqrt(u)*phi(u, kind)

def Vfun(u, kind="sin4"):
    """V(u) = Phi(u) - u Phi'(u) = (1/2) phi(u)/sqrt(u) - u^{3/2} phi'(u)."""
    u = np.asarray(u, dtype=float)
    return 0.5*np.sqrt(u)*phi(u, kind) - u**1.5*phi_d(u, kind)

# ---------------- Riesz vector ----------------
def _support(N):
    return -math.log(2*N/3.0), -math.log(N/3.0)

def psi_v(tau, N, alpha, beta=0.125, kind="sin4"):
    tau = np.asarray(tau, dtype=float)
    u = np.exp(-tau)/N
    w = np.exp(2*alpha*tau) + np.exp(2*beta*tau)
    return Vfun(u, kind)/(math.sqrt(2*math.pi)*w)

def rho_v(tau, N, alpha, beta=0.125, kind="sin4"):
    """|psi_v|^2 * w_H  (the L^2(R,w) density of v_N)"""
    tau = np.asarray(tau, dtype=float)
    u = np.exp(-tau)/N
    w = np.exp(2*alpha*tau) + np.exp(2*beta*tau)
    return Vfun(u, kind)**2/(2*math.pi*w)

def Q_N(N, alpha, beta=0.125, kind="sin4", n=400):
    """Q_N = ||v_N||^2 = (1/2pi) Int |V(e^{-tau}/N)|^2 / w_H dtau (exact, 1-D quadrature)."""
    a, b = _support(N)
    x, wq = np.polynomial.legendre.leggauss(n)
    tau = 0.5*(b-a)*x + 0.5*(a+b)
    return 0.5*(b-a)*float(np.sum(wq*rho_v(tau, N, alpha, beta, kind)))

def v_eval(s, N, alpha, beta=0.125, kind="sin4", n=200):
    """v_N(s) = (1/sqrt(2pi)) Int psi_v(tau) e^{s tau} dtau,  s can be an array (complex)."""
    s = np.atleast_1d(np.asarray(s, dtype=np.complex128))
    a, b = _support(N)
    x, wq = np.polynomial.legendre.leggauss(n)
    tau = 0.5*(b-a)*x + 0.5*(a+b)
    pv = psi_v(tau, N, alpha, beta, kind)
    coef = 0.5*(b-a)*wq*pv/math.sqrt(2*math.pi)
    # v(s) = sum_k coef_k e^{s tau_k}
    return np.exp(s[:, None]*tau[None, :]) @ coef

def tildePhi(s, kind="sin4", n=240):
    """Mellin transform \tildePhi(s) = Int_0^\infty Phi(u)u^{s-1}du = Int_R Phi(e^v)e^{s v} dv."""
    s = np.atleast_1d(np.asarray(s, dtype=np.complex128))
    x, wq = np.polynomial.legendre.leggauss(n)
    a, b = math.log(1/3.0), math.log(2/3.0)
    v = 0.5*(b-a)*x + 0.5*(a+b)
    g = Phi(np.exp(v), kind)
    coef = 0.5*(b-a)*wq*g
    return np.exp(s[:, None]*v[None, :]) @ coef

# ---------------- arithmetic side ----------------
def G_arith(N, kind="sin4"):
    """G(N) = (1/N) sum_{n+m=N,(nm,N)=1} Lambda(n) Lambda(m) phi(n/N) phi(m/N)."""
    lam = {}
    for n in range(2, N):
        if N % 2 == 0 and n % 2 == 0:
            continue
        if math.gcd(n, N) != 1:
            continue
        # Lambda(n)
        m, q, e = n, 2, 0
        while q*q <= m:
            if m % q == 0:
                while m % q == 0:
                    m //= q; e += 1
                break
            q += 1
        if m > 1 and q*q > n and e == 0:
            lam[n] = math.log(n)      # n prime
        elif e > 0 and m == 1:
            lam[n] = math.log(q)      # n = q^e
    tot = 0.0
    for n, ln in lam.items():
        m = N-n
        if m in lam:
            tot += ln*lam[m]*phi(n/N, kind)*phi(m/N, kind)
    return tot/N

def sigma_ser(N):
    return L.S_ser(N)
