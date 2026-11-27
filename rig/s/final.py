"""rig/s/final.py -- final, cross-validated numbers for task-17.

Kernel: TRUE paper kernel E = P - D - K, K from (2.11) K_N(s,zbar) with P_N from ll_core (Euler product).
NOTE: ll_kernel.batch_PN is WRONG for Re w<1 (12.649 vs 7.132 at w=0.12); use ll_core P_N / num_core.logPN_batch.
"""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'rig', 's')); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import ll_core as L
from ll_kernel import vzeta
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
    keep = (lam>0) & (np.gcd(ns,N)==1)
    nsk, lamk = ns[keep], lam[keep]
    H = Hv(gr, h, nsk)
    return float(np.sum(lamk**2/nsk*np.abs(H)**2)), nsk, H

def Kmat(gr):
    pts = np.concatenate([gr.alpha+1j*gr.ts, gr.beta+1j*gr.ts])
    S = pts[:,None]; Z = np.conj(pts)[None,:]; W = S+Z
    SN = L.S_ser(N)
    wf = W.ravel()
    z = vzeta(wf).reshape(W.shape)
    PN = np.exp(nc.logPN_batch(wf, N)).reshape(W.shape)
    K = N**(-W)*SN*z*PN*(G(0.5-S)*G(W)/G(0.5+Z) + G(0.5-Z)*G(W)/G(0.5+S) - G(0.5-S)*G(0.5-Z)/G(1-W))
    den = (1+pts)[:,None]*(1+np.conj(pts))[None,:]
    return K, den

def Kq(gr, h, Kden=None):
    K, den = Kden if Kden else Kmat(gr)
    hh = np.concatenate(h)
    q = gr.dt**2*np.vdot(hh, (K/den)@hh).real
    qabs = gr.dt**2*np.sum(np.abs(hh)[:,None]*np.abs(K/den)*np.abs(hh)[None,:])
    return float(q), float(qabs)

def modelP(gr, h, nmax=3000):
    Lam = lam_table(nmax); ns = np.arange(2,nmax+1); lam = Lam[2:]
    keep = lam>0; nsk, lamk = ns[keep], lam[keep]
    H = Hv(gr, h, nsk); a = (lamk/np.sqrt(nsk))*H
    D = float(np.sum(np.abs(a)**2))
    cross_eq = 0j; cross_opp = 0j
    idx = {int(n): i for i, n in enumerate(nsk)}
    for i, m in enumerate(nsk):
        for k in range(1, 4):
            for sign in (-1, 1):
                tgt = m - sign*k*N
                if tgt in idx: cross_eq += a[i]*np.conj(a[idx[tgt]])
                tgt2 = sign*k*N - m
                if tgt2 in idx: cross_opp += a[i]*np.conj(a[idx[tgt2]])
    return float(D + 2*cross_eq.real - cross_opp.real), D

def main():
    out = []
    Kden06 = None
    for alpha in (0.10, 0.08, 0.06, 0.04):
        gr = Grid(alpha, T=10.0)
        g = np.exp(-gr.ts**2)
        h = [g, g]
        nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)); h = [x/nrm for x in h]
        t0 = time.time()
        qP, A = Pq(gr, h, withA=True)
        qD, nsk, H = Dq(gr, h)
        Kden = Kmat(gr) if alpha == 0.06 else Kden06
        if alpha == 0.06: Kden06 = Kden
        qK, qKabs = Kq(gr, h, Kden)
        rec = dict(alpha=alpha, dt=gr.dt, Tcut=gr.T, P=qP, D=qD, K=qK, Tq=qP-qD-qK,
                   K_abs_bound=qKabs,
                   cs_bound=float(4.0*abs(np.sum(A))**2/(p-1)**2),
                   sumA=float(abs(np.sum(A))), t=round(time.time()-t0,1))
        if alpha == 0.06:
            mP, Dpart = modelP(gr, h)
            rec['modelP'] = mP; rec['modelP_minus_D'] = mP - Dpart
            # rigorous D upper bound: Gaussian tail after nmax=3000
            c = 1.0/math.sqrt(gr.dt*2*np.sum(np.exp(-2*gr.ts**2)))
            from scipy.integrate import quad as sq
            f = lambda u: u*u*math.exp(-u*u/2 - 2*gr.alpha*u)
            tail = 4*c*c*math.pi/(1+gr.alpha)**2*sq(f, math.log(3000), math.log(3000)+40, limit=200)[0]
            rec['D_tail'] = tail; rec['D_rig_upper'] = qD + tail
        out.append(rec)
        print(json.dumps(rec), flush=True)
    # w0 scan at alpha=0.06
    for w0 in (0.7, 1.5, 2.0):
        alpha = 0.06; gr = Grid(alpha, T=10.0)
        g = np.exp(-(gr.ts/w0)**2); h = [g,g]
        nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)); h=[x/nrm for x in h]
        qP,_ = Pq(gr,h,withA=True); qD,_,_ = Dq(gr,h); qK,_ = Kq(gr,h,Kden06)
        rec = dict(alpha=alpha, w0=w0, P=qP, D=qD, K=qK, T=qP-qD-qK)
        out.append(rec); print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(ROOT,'rig','s','final.json'),'w'), indent=1)
    print("DONE", flush=True)

if __name__ == "__main__":
    main()
