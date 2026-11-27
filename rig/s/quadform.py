"""rig/s/quadform.py -- TRUE-operator quadratic forms for fixed smooth h.

All L'/L values from ll_core.g_chi (true Euler product / Hurwitz zeta). No model substitution.

Normalisation: physical L^2(Gamma_N) norm  ||h||^2 = dt sum_i |h_i|^2 = 1.

<P h,h> = (2/phi) sum_chi |A_chi|^2,   A_chi = dt sum_i conj(h_i) g_chi(s_i)/(1+s_i)
<D h,h> = sum_{(n,N)=1} Lambda^2(n)/n |H(n)|^2,  H(n) = dt sum_i conj(h_i) n^{-s_i}/(1+s_i)
<K h,h> = dt^2 sum_ij conj(h_i) K_N(s_i, conj(s_j)) h_j / ((1+s_i)(1+conj(s_j)))
"""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
import ll_core as L
from ll_kernel import batch_PN, vzeta, D_N_batch
from scipy.special import gamma as G

def lam_table(nmax):
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam

class Grid:
    def __init__(self, alpha, beta=0.125, T=10.0, dt=None):
        self.alpha, self.beta = alpha, beta
        self.dt = dt if dt else alpha/2.0
        self.T = T
        self.ts = np.arange(-T, T+self.dt/2, self.dt)

def Hvals(gr, h_lines, ns):
    ln = np.log(ns.astype(float)); out = np.zeros(len(ns), dtype=np.complex128)
    for a, sig in enumerate((gr.alpha, gr.beta)):
        h = h_lines[a]
        fac = np.conj(h)/(1+sig+1j*gr.ts)
        out += ns.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln, gr.ts))*fac[None,:], gr.ts, axis=1)
    return out

def quadP(gr, h_lines, p):
    CHI, js = L.char_table(p); dt = gr.dt
    A = np.zeros(len(js), dtype=np.complex128)
    for a, sig in enumerate((gr.alpha, gr.beta)):
        h = h_lines[a]
        for i, t in enumerate(gr.ts):
            if h[i] == 0: continue
            g = L.g_chi(sig+1j*t, p, CHI)
            A += dt*np.conj(h[i])*g/(1+sig+1j*t)
    return float(2.0/(p-1)*np.sum(np.abs(A)**2)), A

def quadD(gr, h_lines, N, nmax=900):
    Lam = lam_table(nmax)
    ns = np.arange(2, nmax+1); lam = Lam[2:]
    keep = (lam > 0) & (np.gcd(ns, N) == 1)
    nsk, lamk = ns[keep], lam[keep]
    H = Hvals(gr, h_lines, nsk)
    return float(np.sum(lamk**2/nsk*np.abs(H)**2)), nsk, H

def quadK(gr, h_lines, N):
    ts = gr.ts; dt = gr.dt; nt = len(ts); SN = L.S_ser(N)
    sig = (gr.alpha, gr.beta)
    r = [h_lines[a]/np.conj(1+sig[a]+1j*ts) for a in (0,1)]
    lags = np.arange(-(nt-1), nt)*dt
    tot = 0.0 + 0j
    for a in (0,1):
        sa = sig[a]; s = sa+1j*ts
        for b in (0,1):
            sb = sig[b]; zc = sb-1j*ts   # z_j = conj(point j)
            w = sa+sb+1j*lags
            Nwz = N**(-w)*SN*vzeta(w)*batch_PN(w, N)     # N^{-w} SN zeta(w) PN(w)
            GW = G(w); Giw = 1.0/G(1.0-w)
            A0 = np.conj(r[a]); B0 = r[b]
            pieces = [
                (A0*G(0.5-s),      B0/G(0.5+zc),  Nwz*GW),
                (A0/G(0.5+s),      B0*G(0.5-zc),  Nwz*GW),
                (-A0*G(0.5-s),     B0*G(0.5-zc),  Nwz*Giw),
            ]
            for Ai, Bj, Phi in pieces:
                C = np.convolve(Ai, Bj[::-1])
                tot += np.sum(C*Phi)
    return float((tot*dt**2).real)

def report(alpha, T=10.0, w0=1.0, N=194, doprint=True):
    p = N//2; gr = Grid(alpha, T=T)
    def hf(a, ts): return np.exp(-(ts/w0)**2)
    h = [hf(a, gr.ts) for a in (0,1)]
    nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h))
    h = [x/nrm for x in h]
    t0 = time.time()
    qP, A = quadP(gr, h, p)
    qD, ns, H = quadD(gr, h, N)
    qK = quadK(gr, h, N)
    qT = qP - qD - qK
    out = dict(alpha=alpha, T=T, dt=gr.dt, nt=len(gr.ts), w0=w0, norm2=gr.dt*sum(np.sum(np.abs(x)**2) for x in h),
               P=float(qP), D=float(qD), K=float(qK), Tq=float(qT), t=time.time()-t0)
    if doprint:
        print(f"alpha={alpha} T={T} dt={gr.dt} w0={w0}: <P>={qP:.6f}  <D>={qD:.6f}  <K>={qK:+.3e}  <T>={qT:.6f}  [{out['t']:.1f}s]", flush=True)
    return out, gr, h, A, (ns, H)

if __name__ == "__main__":
    res = []
    for alpha in (0.10, 0.08, 0.06, 0.04):
        o, *_ = report(alpha); res.append(o)
    json.dump(res, open(os.path.join(ROOT,"rig","s","quadform.json"),"w"), indent=1)
    print("DONE")
