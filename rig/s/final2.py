"""rig/s/final2.py -- lean final numbers (task-17). NOTE: ll_kernel.batch_PN is WRONG for Re w<1;
use ll_core.P_N / num_core.logPN_batch."""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import ll_core as L
import num_core as nc
from scipy.special import gamma as G

N = 194; p = 97

def lam_table(nmax):
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam

class Grid:
    def __init__(self, alpha, beta=0.125, T=10.0):
        self.alpha, self.beta, self.T = alpha, beta, T
        self.dt = alpha/2.0
        self.ts = np.arange(-T, T+self.dt/2, self.dt)

def Hv(gr, h, ns):
    ln = np.log(ns.astype(float)); out = np.zeros(len(ns), complex)
    for a, sig in enumerate((gr.alpha, gr.beta)):
        fac = np.conj(h[a])/(1+sig+1j*gr.ts)
        out += ns.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,gr.ts))*fac[None,:], gr.ts, axis=1)
    return out

def Pq(gr, h, withA=False):
    CHI, js = L.char_table(p); dt = gr.dt
    A = np.zeros(len(js), complex)
    for a, sig in enumerate((gr.alpha, gr.beta)):
        for i, t in enumerate(gr.ts):
            if h[a][i] == 0: continue
            g = L.g_chi(sig+1j*t, p, CHI)
            A += dt*np.conj(h[a][i])*g/(1+sig+1j*t)
    q = float(2.0/(p-1)*np.sum(np.abs(A)**2))
    return (q, A) if withA else q

def Dq(gr, h, nmax=3000):
    Lam = lam_table(nmax); ns = np.arange(2, nmax+1); lam = Lam[2:]
    keep = (lam>0) & (np.gcd(ns,N)==1); nsk, lamk = ns[keep], lam[keep]
    H = Hv(gr, h, nsk)
    return float(np.sum(lamk**2/nsk*np.abs(H)**2)), nsk, H

def Kq(gr, h):
    """<K> = dt^2 sum_ij conj(h_i) K_N(s_i,zbar_j) h_j / den_ij, block Toeplitz (explicit kernel)."""
    ts = gr.ts; dt = gr.dt; nt = len(ts); SN = L.S_ser(N)
    sig = (gr.alpha, gr.beta)
    lags = np.arange(-(nt-1), nt)*dt
    ii = np.arange(nt)[:,None] - np.arange(nt)[None,:] + (nt-1)   # lag index matrix
    tot = 0.0; totabs = 0.0
    for a in (0,1):
        sa = sig[a]; s = sa+1j*ts
        dA = 1.0/(1+s); XA = G(0.75-s/2)/G(0.75+s/2)
        for b in (0,1):
            sb = sig[b]; z = sb-1j*ts     # zbar_j = conj(point_j)
            dB = 1.0/(1+z); XB = G(0.75-z/2)/G(0.75+z/2)
            w = sa+sb+1j*lags
            zw = np.array([L.zeta_c(x) for x in w])
            PNw = np.exp(nc.logPN_batch(w, N))
            f = SN*(np.pi/N)**w*PNw*zw
            Ai = np.conj(h[a])*dA*XA
            Bj = h[b]*np.conj(dB)*np.conj(XB)
            F = f[ii]
            tot += float(np.sum(np.outer(Ai,Bj)*F).real)
            totabs += float(np.sum(np.abs(Ai)[:,None]*np.abs(Bj)[None,:]*np.abs(F)))
    return tot*dt**2, totabs*dt**2

def modelP(gr, h, nmax=3000):
    Lam = lam_table(nmax); ns = np.arange(2,nmax+1); lam = Lam[2:]
    keep = lam>0; nsk, lamk = ns[keep], lam[keep]
    H = Hv(gr, h, nsk); a = (lamk/np.sqrt(nsk))*H
    Dpart = float(np.sum(np.abs(a)**2))
    idx = {int(n): i for i, n in enumerate(nsk)}
    cross_eq = 0j; cross_opp = 0j
    for i, m in enumerate(nsk):
        for k in range(1, 4):
            for sgn in (-1,1):
                tgt = m - sgn*k*N
                if tgt in idx: cross_eq += a[i]*np.conj(a[idx[tgt]])
                tgt2 = sgn*k*N - m
                if tgt2 in idx: cross_opp += a[i]*np.conj(a[idx[tgt2]])
    return float(Dpart + 2*cross_eq.real - cross_opp.real), Dpart

def run(alpha=0.06, w0=1.0, full=False):
    gr = Grid(alpha, T=10.0)
    g = np.exp(-(gr.ts/w0)**2); h = [g,g]
    nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)); h=[x/nrm for x in h]
    t0=time.time(); qP, A = Pq(gr, h, withA=True); qD,nsk,H = Dq(gr,h); qK,qKabs = Kq(gr,h)
    rec = dict(alpha=alpha, w0=w0, dt=gr.dt, nt=len(gr.ts), P=qP, D=qD, K=qK, Tq=qP-qD-qK,
               K_abs=qKabs, cs_bound=float(4.0*abs(np.sum(A))**2/(p-1)**2), sumA=float(abs(np.sum(A))))
    if full:
        mP, Dpart = modelP(gr, h); rec['modelP']=mP; rec['modelP_minus_D']=mP-Dpart
        c = 1.0/math.sqrt(gr.dt*2*np.sum(np.exp(-2*gr.ts**2)))
        from scipy.integrate import quad as sq
        f = lambda u: u*u*math.exp(-u*u/2 - 2*gr.alpha*u)
        tail = 4*c*c*math.pi/(1+gr.alpha)**2*sq(f, math.log(3000), math.log(3000)+40, limit=200)[0]
        rec['D_tail']=tail; rec['D_rig_upper']=qD+tail
    rec['sec']=round(time.time()-t0,1)
    print(json.dumps(rec), flush=True)
    return rec

if __name__ == "__main__":
    out=[run(0.06, 1.0, full=True), run(0.10, 1.0, full=True), run(0.04, 1.0), run(0.06, 0.7), run(0.06, 1.5)]
    json.dump(out, open(os.path.join(ROOT,'rig','s','final2.json'),'w'), indent=1)
    print('DONE', flush=True)
