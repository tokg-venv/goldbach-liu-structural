"""
routea/toperator.py -- the Li-Liu residual operator T_N on the strip Hardy space,
discretised on the two boundary lines Gamma_N = (alpha+iR) U (beta+iR).

  <T_N v, v> = sum_{x,y in {alpha,beta}} int int  E_N(s_i, conj(z_j))
                / ((1+s_i)(1+conj(z_j)))  v(z_j) conj(v(s_i))  du dt

E_N = P_N - D_N - K_N, each part with exploitable structure:
  P_N(s,zbar) = (2/phi(N)) sum_chi g_chi(s) g_{chibar}(z)         -> rank <= phi(N)/2
  D_N(s+zbar)                                                      -> Hankel in t_i - u_j
  K_N(s,zbar) = A(s+zbar) K_-(s,zbar), A(w)=N^{-w}S(N)zeta(w)PN(w)  -> 3 separable terms x Hankel
"""
import numpy as np, math, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ll_core as L
import fastzeta as FZ
from riesz import v_eval
from scipy.special import gamma as Gamma
from scipy.signal import fftconvolve

# ---------------- PN (Beta-model Euler product) -----------------
def _tail_int_vec(w, X=L._XP, npts=2000):
    V = 40.0/np.maximum(np.asarray(w).real, 1e-6)
    vv = np.linspace(0.0, 1.0, npts)
    out = np.zeros_like(w, dtype=np.complex128)
    for Vv in np.unique(np.round(V, 10)):
        m = np.isclose(V, Vv); vs = vv*Vv
        f = np.exp(-np.outer(w[m], vs))/(math.log(X)+vs)[None, :]
        out[m] = X**(-w[m])*np.trapezoid(f, vs, axis=1)
    return out

def PN_vec(w, N, X=L._XP):
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    tot = np.zeros_like(w)
    for p, lp in zip(L._PR_XP_o, L._LPR):
        if N % p: tot += np.log1p(p**(-w)/(p-2))
    tot += _tail_int_vec(w, X) - 0.5*_tail_int_vec(2*w, X)
    return np.exp(tot)

def A_of_w(w, SN, N):
    return np.exp(-w*math.log(N))*SN*FZ.zeta_arr(w)*PN_vec(w, N)

# ---------------- grids ----------------
def make_grid(T, Nt):
    dt = 2.0*T/(Nt-1)
    t = (np.arange(Nt)-(Nt-1)/2.0)*dt
    return t, dt

def g_matrix(t, x, p, CHI, chunk=96):
    nch = CHI.shape[0]; Nt = len(t)
    G = np.zeros((Nt, nch), dtype=np.complex128)
    for i in range(0, Nt, chunk):
        for k, s in enumerate(x + 1j*t[i:i+chunk]):
            G[i+k, :] = L.g_chi(s, p, CHI)
    return G

def _xcorr(g, f):
    return fftconvolve(g, f[::-1], mode="full")

def quad_form(N=194, alpha=0.06, beta=0.125, kind="sin4", T=12.0, Nt=1501,
              parts=("P","D","K"), verbose=True):
    p = N//2
    CHI, js = L.char_table(p); phiN = float(p-1); SN = L.S_ser(N)
    t, dt = make_grid(T, Nt); Ngt = len(t); lines = (alpha, beta)
    if verbose: print(f"  [build] N={N} a={alpha} b={beta} T={T} Nt={Ngt} dt={dt:.5g} phi={kind}")
    perm = np.array([js.index((p-1-j) % (p-1)) for j in js])
    mm = np.arange(-(Ngt-1), Ngt); mdt = mm*dt
    vs = {x: v_eval(x+1j*t, N, alpha, beta, kind) for x in lines}
    if verbose: print("    max|v|: " + ", ".join(f"x={x:.3f}:{np.max(np.abs(vs[x])):.4g}" for x in lines))
    Gm = {}
    if "P" in parts:
        for x in lines: Gm[x] = g_matrix(t, x, p, CHI)
        if verbose: print("    g_chi matrices done")
    res = {}; cache = {}
    for x in lines:
        s = x + 1j*t; Vbar = np.conj(vs[x]); Vs = Vbar/(1+s)
        G05ms = Gamma(0.5-s); G05ps = Gamma(0.5+s)
        for y in lines:
            zbar = y - 1j*t; wz = vs[y]/(1+zbar)
            if "P" in parts:
                # P_N(s,zbar) = (2/phi) sum_chi g_chi(s) conj(g_chi(z)),
                # kernel = (2/phi) sum_chi u_chi(s) conj(u_chi(z)),  u_chi = g_chi/(1+s)
                # => quadratic form = (2/phi) sum_chi | Int u_chi(z) conj(v(z)) |dz| |^2   (>=0)
                bb = dt*np.sum((Gm[y]/(1+y+1j*t)[:,None])*np.conj(vs[y])[:,None], axis=0)
                res["P"] = res.get("P", 0.0) + (2.0/phiN)*float(np.sum(np.abs(bb)**2))
            if "D" in parts or "K" in parts:
                c = x+y; key = round(c, 12)
                if key not in cache:
                    w = c + 1j*mdt
                    cache[key] = dict(w=w)
                    if "D" in parts: cache[key]["D"] = FZ.D_arr(w, N)
                    if "K" in parts: cache[key]["A"] = A_of_w(w, SN, N)
                ent = cache[key]; w = ent["w"]
                if "D" in parts:
                    cc = _xcorr(Vs, wz)
                    res["D"] = res.get("D", 0.0) - dt*dt*np.real(np.sum(ent["D"]*cc))
                if "K" in parts:
                    Aw = ent["A"]
                    G05pzbar = Gamma(0.5+zbar); G05mzbar = Gamma(0.5-zbar)
                    Gw = Gamma(w); Giw = Gamma(1-w)
                    cc1 = _xcorr(G05ms*Vs, wz/G05pzbar)
                    cc2 = _xcorr(Vs/G05ps, G05mzbar*wz)
                    cc3 = _xcorr(G05ms*Vs, G05mzbar*wz)
                    T123 = np.sum((Aw*Gw)*cc1) + np.sum((Aw*Gw)*cc2) - np.sum((Aw/Giw)*cc3)
                    res["K"] = res.get("K", 0.0) - dt*dt*np.real(T123)
    return res
