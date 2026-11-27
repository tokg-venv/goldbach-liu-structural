
"""falsify/hexid.py -- independent numerical check of the Hexagon 2611.00788 identity (3):

    < T_N v_g , v_f >  =  - B_N(b)/N ,
    B_N(b) = sum_{1<=m<N,(m,N)=1} Lambda(m) b(m) [Lambda(N-m) - Lambda(N+m)],
    f(u) = b(N u),  g in C_c^inf(4/5,6/5), g == 1 on [9/10,11/10].

Riesz vectors: paper Prop 7.4 / route-a riesz.py (verified there):
    H^2(S) = { U_H psi },  (U_H psi)(s) = (1/sqrt(2pi)) Int psi(tau) e^{s tau} dtau,
    w_H(tau) = e^{2 alpha tau}+e^{2 beta tau},  ||h||^2 = Int |psi|^2 w_H dtau,
    ell_f(h) = (1/2pi i) Int_(sigma) N^s (1+s) tildePhi(s) h(s) ds,
    Phi(u)= sqrt(u) f(u), V = Phi - u Phi'  =>  tildeV(s) = (1+s) tildePhi(s),
    psi_v(tau) = V(e^{-tau}/N) / (sqrt(2 pi) w_H(tau)),
    v_f(s) = (1/sqrt(2pi)) Int psi_v(tau) e^{s tau} dtau.
The convention Phi = sqrt(u) f is the one that reproduces the printed norm formula (2).
We also test the alternative Phi = u f (V = -u^2 f') to see which one the identity needs.
"""
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'falsify'))
import numpy as np
import ll_core as L
import toperator as TO

PI = math.pi

def smoothstep(x):
    x = np.clip(x, 0.0, 1.0)
    return x**4*(35 - 84*x + 70*x*x - 20*x**3)

def make_b(N, a0=6.0, a1=12.0):
    """b(t) = sin(pi (t-a0)/(a1-a0))^4 on [a0,a1] (compactly supported, C^3)."""
    def b(t):
        t = np.asarray(t, dtype=float); out = np.zeros_like(t)
        m = (t > a0) & (t < a1)
        out[m] = np.sin(PI*(t[m]-a0)/(a1-a0))**4
        return out
    def bd(t):
        t = np.asarray(t, dtype=float); out = np.zeros_like(t)
        m = (t > a0) & (t < a1)
        x = PI*(t[m]-a0)/(a1-a0)
        out[m] = 4*PI/(a1-a0)*np.sin(x)**3*np.cos(x)
        return out
    return b, bd

def make_g():
    """g == 1 on [0.9,1.1], smooth transition, 0 outside [0.8,1.2] (in u)."""
    def g(u):
        u = np.asarray(u, dtype=float); out = np.zeros_like(u)
        m1 = (u > 0.8) & (u < 0.9); out[m1] = smoothstep((u[m1]-0.8)/0.1)
        m2 = (u >= 0.9) & (u <= 1.1); out[m2] = 1.0
        m3 = (u > 1.1) & (u < 1.2); out[m3] = smoothstep((1.2-u[m3])/0.1)
        return out
    def gd(u):
        u = np.asarray(u, dtype=float); out = np.zeros_like(u)
        m1 = (u > 0.8) & (u < 0.9)
        x = (u[m1]-0.8)/0.1
        dx = x**3*(140 - 336*x + 210*x*x - 40*x**3)   # d/dx of smoothstep
        out[m1] = dx/0.1
        m3 = (u > 1.1) & (u < 1.2)
        x = (1.2-u[m3])/0.1
        dx = x**3*(140 - 336*x + 210*x*x - 40*x**3)
        out[m3] = -dx/0.1
        return out
    return g, gd

def v_riesz(fun, dfun, N, alpha, beta, convention="sqrt", ngl=300):
    """Return callable v(s) for complex s array, plus its tau-support."""
    def V(u):
        u = np.asarray(u, dtype=float)
        if convention == "sqrt":
            return 0.5*np.sqrt(u)*fun(u) - u**1.5*dfun(u)
        else:  # Phi = u f  ->  V = -u^2 f'
            return -u*u*dfun(u)
    # tau support: u = e^{-tau}/N in support(f)
    us = np.sort(fun(_support_probe(fun)))
    # find support numerically on a fine log grid
    v = np.exp(np.linspace(-12, 3, 400001))
    val = np.abs(V(v)) + np.abs(fun(v))
    idx = np.nonzero(val > 1e-14*max(val.max(), 1e-300))[0]
    umin, umax = v[idx[0]], v[idx[-1]]
    tmin, tmax = -math.log(N*umax), -math.log(N*umin)
    x, wq = np.polynomial.legendre.leggauss(ngl)
    tau = 0.5*(tmax-tmin)*x + 0.5*(tmax+tmin)
    wt = 0.5*(tmax-tmin)*wq
    u = np.exp(-tau)/N
    wH = np.exp(2*alpha*tau) + np.exp(2*beta*tau)
    psi = V(u)/(math.sqrt(2*PI)*wH)
    coef = wt*psi/math.sqrt(2*PI)
    def vf(s):
        s = np.atleast_1d(np.asarray(s, dtype=np.complex128))
        return np.exp(s[:,None]*tau[None,:]) @ coef
    return vf, (tmin, tmax, umin, umax)

def _support_probe(fun):
    # only used for sorting an empty array guard; not needed
    return np.array([1.0])

def Lam(n):
    n = int(n); m, q, e = n, 2, 0
    while q*q <= m:
        if m % q == 0:
            while m % q == 0: m //= q; e += 1
            break
        q += 1
    if e == 0 and n > 1: return math.log(n)
    if m == 1: return math.log(q)
    return 0.0

def B_N(N, b):
    tot = 0.0
    for m in range(1, N):
        if math.gcd(m, N) != 1: continue
        bm = float(b(m))
        if bm == 0: continue
        tot += Lam(m)*bm*(Lam(N-m) - Lam(N+m))
    return tot

def norm_formula(fun, dfun, N, alpha, beta, convention="sqrt", ngl=2000):
    """||v_f||^2 = (1/2pi) Int (N u)^{2a} |f/2 - u f'|^2 / (1+(Nu)^{-2(beta-alpha)}) du  (Hexagon (2))
    -- with the sqrt convention; for the alternative convention we use the general 1/2pi Int |V|^2/(u w_H) du."""
    if convention == "sqrt":
        lo, hi = 1e-6, 1.0
        x, wq = np.polynomial.legendre.leggauss(ngl)
        # integrate in v = log u
        vlo, vhi = math.log(1e-7), math.log(3.0)
        vv = 0.5*(vhi-vlo)*x + 0.5*(vhi+vlo)
        wt = 0.5*(vhi-vlo)*wq
        u = np.exp(vv)
        integ = (N*u)**(2*alpha)*(fun(u)/2 - u*dfun(u))**2/(1+(N*u)**(-2*(beta-alpha)))
        return float(np.sum(wt*integ)/(2*PI))
    else:
        vlo, vhi = math.log(1e-7), math.log(3.0)
        x, wq = np.polynomial.legendre.leggauss(ngl)
        vv = 0.5*(vhi-vlo)*x + 0.5*(vhi+vlo); wt = 0.5*(vhi-vlo)*wq
        u = np.exp(vv); tau = -np.log(N*u)
        wH = np.exp(2*alpha*tau)+np.exp(2*beta*tau)
        V = -u*u*dfun(u)
        integ = V**2/(u*wH)
        return float(np.sum(wt*integ)/(2*PI))

def run(N=194, alpha=0.10, beta=0.125, T=20.0, dt=None, convention="sqrt", a0=6.0, a1=12.0, verbose=True):
    dt = dt or alpha/2
    op = TO.Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt)
    op.A = op.A_matrix()
    t = op.t
    b, bd = make_b(N, a0, a1)
    f  = lambda u: b(N*np.asarray(u, dtype=float))
    fd = lambda u: N*bd(N*np.asarray(u, dtype=float))
    g, gd = make_g()
    vf, sf = v_riesz(f, fd, N, alpha, beta, convention)
    vg, sg = v_riesz(g, gd, N, alpha, beta, convention)
    s = np.concatenate([alpha+1j*t, beta+1j*t])
    VF = vf(s); VG = vg(s)
    TvG = op.matvec(VG)
    lhs = dt*np.sum(TvG*np.conj(VF))
    # quadratic forms for reference
    normf = dt*np.sum(np.abs(VF)**2); normg = dt*np.sum(np.abs(VG)**2)
    rhs = -B_N(N, b)/N
    nf2 = norm_formula(f, fd, N, alpha, beta, convention)
    # also the "self" entry <T v_g, v_g>
    selfg = dt*np.sum(op.matvec(VG)*np.conj(VG))
    res = dict(N=N, alpha=alpha, beta=beta, T=T, dt=dt, convention=convention,
               lhs_complex=[float(lhs.real), float(lhs.imag)],
               rhs=float(rhs), ratio_lhs_rhs=float(lhs.real/rhs) if rhs != 0 else None,
               normvf2=float(normf), normvf2_formula=float(nf2),
               normvg2=float(normg), self_g=float(selfg.real),
               B=float(B_N(N,b)), support_vf=sf)
    if verbose:
        print(f"N={N} alpha={alpha} T={T} dt={dt} conv={convention}", flush=True)
        print(f"   <T v_g, v_f> = {lhs.real:+.10e} {lhs.imag:+.3e}i", flush=True)
        print(f"   -B_N(b)/N    = {rhs:+.10e}      ratio LHS/RHS = {lhs.real/rhs if rhs else float('nan'):+.8f}", flush=True)
        print(f"   ||v_f||^2 = {normf:.8f}   formula(2) = {nf2:.8f}   ||v_g||^2 = {normg:.8e}", flush=True)
        print(f"   <T v_g,v_g> = {selfg.real:+.8e}    (v_f support tau {sf[0]:.3f}..{sf[1]:.3f})", flush=True)
    return res

if __name__ == "__main__":
    out=[]
    for conv in ("sqrt","linear"):
        for alpha in (0.10, 0.06):
            out.append(run(alpha=alpha, convention=conv))
    import json
    json.dump(out, open(os.path.join(ROOT,'falsify','hexid.json'),'w'), indent=1)
    print("DONE")
