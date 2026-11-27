
"""Compact-support spectrum test: h with hat h supported in |xi| <= Xi.
Identity prediction: <P>=<D> exactly when e^Xi < N/2."""
import numpy as np, math, json
import ll_core as L

def bump(xi, Xi):
    out = np.zeros_like(xi)
    m = np.abs(xi) < Xi
    out[m] = np.exp(-1.0/(1.0-(xi[m]/Xi)**2))
    return out

def h_of_t(ts, Xi, nq=4001):
    xi = np.linspace(-Xi, Xi, nq)
    bh = bump(xi, Xi)
    w = np.full(nq, xi[1]-xi[0]); w[0]*=0.5; w[-1]*=0.5
    return (np.exp(1j*np.outer(ts, xi)) @ (bh*w))/(2*math.pi)

def run(N, p, Xi, alpha=0.06, beta=0.125, nmax=6000, T=60.0, nt=48001):
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax: Lam[pk]=lq; pk*=q
    ts = np.linspace(-T, T, nt)
    h = h_of_t(ts, Xi)
    ns = np.arange(2, nmax+1); lam = Lam[2:nmax+1]
    keep = (lam>0) & (np.gcd(ns,N)==1); nsk, lamk = ns[keep], lam[keep]
    ln = np.log(nsk.astype(float))
    H = np.zeros(len(nsk), dtype=complex)
    for sig in (alpha, beta):
        fac = np.conj(h)/(1+sig+1j*ts)
        H += nsk.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,ts))*fac[None,:], ts, axis=1)
    Dv = float(np.sum(lamk**2/nsk*np.abs(H)**2))
    CHI,_ = L.char_table(p)
    chip = CHI[:, (nsk % p)-1]
    A = -(((lamk/np.sqrt(nsk))*H) @ chip.T)
    Pv = float(2.0/(p-1)*np.sum(np.abs(A)**2))
    return Pv, Dv

if __name__ == "__main__":
    res=[]
    for N,p in [(194,97)]:
        thr = math.log(N/2.0)
        print(f"N={N}: threshold Xi_c = log(N/2) = {thr:.3f}", flush=True)
        for Xi in [0.5, 1.0, 2.0, 3.0, 4.0, 4.5, 5.0, 6.0]:
            Pv,Dv = run(N,p,Xi)
            print(f"  Xi={Xi:4.1f} (e^Xi={math.exp(Xi):8.2f})  <P>={Pv:12.6f} <D>={Dv:12.6f}  P/D={Pv/Dv if Dv>1e-30 else float('nan'):.8f}", flush=True)
            res.append(dict(N=N,Xi=Xi,P=Pv,D=Dv))
    json.dump(res, open("cpct_identity.json","w"), indent=1)
