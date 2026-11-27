"""routea/test_riesz.py -- validate the explicit Riesz vector v_N:
   (A) ell_N(h) computed by a genuine 2-D contour integral  ==  <h,v_N>  (Riesz property)
   (B) v_N(s) computed two independent ways
   (C) Q_N by (7.15) cross-check, and the arithmetic side c_phi*S(N)-G(N)
Run:  ./.venv/bin/python routea/test_riesz.py
"""
import numpy as np, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from riesz import (phi, phi_d, c_phi, Vfun, psi_v, Q_N, v_eval, tildePhi,
                   G_arith, sigma_ser, _support)
import ll_core as L

def test_riesz_property(N=194, alpha=0.06, beta=0.125, kind="sin4", sigma=0.08, verbose=True):
    a, b = _support(N); tau0 = 0.5*(a+b); scl = 0.25*(b-a)
    psi_t = lambda tau: np.exp(-((tau-tau0)/scl)**2)
    T, dt, nt = 60.0, 0.05, 2401
    ts = np.linspace(-T, T, nt)
    taus = np.linspace(tau0-6*scl, tau0+6*scl, 1200)
    wt = np.gradient(taus)
    ptest = psi_t(taus)
    s = sigma + 1j*ts
    h = (np.exp(s[:, None]*taus[None, :]) @ (ptest*wt))/math.sqrt(2*math.pi)
    tp = tildePhi(s, kind)
    integrand = N**s*tp*(1+s)*h
    lhs = float(np.real(np.trapezoid(integrand, ts)/(2*math.pi)))
    tau_all = np.linspace(a-0.5, b+0.5, 2000)
    wq = np.gradient(tau_all)
    rhs = float(np.sum(psi_t(tau_all)*psi_v(tau_all, N, alpha, beta, kind)*
                       (np.exp(2*alpha*tau_all)+np.exp(2*beta*tau_all))*wq))
    if verbose:
        print(f"  [Riesz property] N={N} alpha={alpha} sigma={sigma} phi={kind}")
        print(f"    ell_N(h)  = {lhs:.12e}")
        print(f"    <h, v_N>  = {rhs:.12e}")
        print(f"    rel.diff  = {abs(lhs-rhs)/max(abs(rhs),1e-300):.3e}")
    return lhs, rhs

def test_v_two_ways(N=194, alpha=0.06, beta=0.125, kind="sin4"):
    pts = np.array([alpha+0.3j, alpha+2.0j, beta-1.0j, 0.5*(alpha+beta)+0.0j])
    v1 = v_eval(pts, N, alpha, beta, kind, n=200)
    a, b = _support(N)
    x, wq = np.polynomial.legendre.leggauss(300)
    tau = 0.5*(b-a)*x + 0.5*(a+b)
    u = np.exp(-tau)/N
    w = np.exp(2*alpha*tau)+np.exp(2*beta*tau)
    integ = Vfun(u, kind)/w*np.exp(pts[:, None]*tau[None, :])
    v2 = 0.5*(b-a)*np.sum(wq[None, :]*integ, axis=1)/(2*math.pi)
    return np.max(np.abs(v1-v2)/np.maximum(np.abs(v2), 1e-30))

if __name__ == "__main__":
    N = 194; alpha = 0.06; beta = 0.125
    print("=== route A: explicit Riesz vector checks ===")
    for kind in ("sin4", "plateau"):
        print(f"\nphi = {kind}:  c_phi = {c_phi(kind):.12f}")
        test_riesz_property(N, alpha, beta, kind)
    print("\n[v two ways] max rel diff =", f"{test_v_two_ways(N,alpha,beta,'sin4'):.3e}")
    print("\n--- Q_N (paper Prop 7.4) ---")
    for aa in (0.04, 0.06, 0.08, 0.10):
        q = Q_N(N, aa, beta, "sin4")
        q2 = Q_N(N, aa, beta, "sin4", n=800)
        print(f"  alpha={aa:.2f}: Q_N={q:.6f}   (n=800: {q2:.6f})")
    print("\n--- arithmetic side ---")
    for kind in ("sin4", "plateau"):
        S = sigma_ser(N); G = G_arith(N, kind); c = c_phi(kind)
        print(f"  {kind}: S(N)={S:.10f} c_phi={c:.10f} c_phi*S={c*S:.10f} G(N)={G:.10f} c_phi*S-G={c*S-G:.10f}")
