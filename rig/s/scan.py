"""rig/s/scan.py -- (a) rigorous D bound, (b) crude K bound, (c) model-P / zero-part diagnostic."""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'rig','s'))
from quadform import Grid, Hvals, quadP, quadD, quadK, lam_table
import ll_core as L

N = 194; p = 97

def modelP(gr, h, nmax=3000):
    """<P>_model = sum_{m,n} Lam(m)Lam(n)/sqrt(mn) H(m)conj(H(n)) (1_{m=n mod N} - 1_{m=-n mod N})
       (the illegal Dirichlet-series model: expected = <D> for band-limited h; for Gaussian differs only
        by congruence cross terms, NOT by zeros)."""
    Lam = lam_table(nmax)
    ns = np.arange(2, nmax+1); lam = Lam[2:]
    keep = lam > 0
    nsk, lamk = ns[keep], lam[keep]
    H = Hvals(gr, h, nsk)
    a = (lamk/np.sqrt(nsk))*H            # coefficients
    # sum over pairs with m=n mod N: m-n = kN ;  m+n = kN
    mp = nsk % N
    tot = 0.0
    # m=n
    tot += float(np.sum(np.abs(a)**2))
    for k in (1,-1,2,-2,3,-3):
        prod = 0j
        for i, mi in enumerate(nsk):
            target = (mi - k*N) if k>0 else (mi + (-k)*N)  # m - n = k N -> n = m - kN
            # (m=n mod N case)
            if k > 0: target = mi - k*N
            else: target = mi - k*N
            if target < 2 or target > nmax: continue
            j = np.searchsorted(nsk, target)
            if j < len(nsk) and nsk[j] == target:
                prod += a[i]*np.conj(a[j])
        if k > 0: tot += 2*float(np.real(prod))
    # m = -n mod N -> m + n = kN
    for k in (1,2,3):
        prod = 0j
        for i, mi in enumerate(nsk):
            target = k*N - mi
            if target < 2 or target > nmax: continue
            j = np.searchsorted(nsk, target)
            if j < len(nsk) and nsk[j] == target:
                prod += a[i]*np.conj(a[j])
        tot -= float(np.real(prod))
    return tot

def Dbound(gr, h, nmax=3000):
    """(a) <D> = sum Lambda^2(n)/n |H(n)|^2 exactly; rigorous tail via Gaussian bound."""
    Dt, nsk, H = quadD(gr, h, N, nmax=nmax)
    # rigorous tail: |H(n)| <= c*sqrt(pi)*e^{-(log n)^2/4}*(n^-a+n^-b)/(1+a)  (a=alpha)
    # c: ||h||=1 in discrete normalisation; h_a(t) = c*exp(-t^2).  compute c used
    ts = gr.ts
    c = 1.0/math.sqrt(gr.dt*2*np.sum(np.exp(-2*ts**2)))
    al, be = gr.alpha, gr.beta
    # tail sum bound: sum_{n>nmax} Lam^2(n)/n * (log n)^2 *4n^{-2al} * e^{-(log n)^2/2} * c^2 pi/(1+al)^2
    from scipy.integrate import quad as sq
    C = 4*c*c*math.pi/(1+al)**2
    f = lambda u: (u**2)*math.exp(-u*u/2 - 2*al*u)   # u=log n; dn = n du -> n^{-1}dn = du
    tail = C*sq(f, math.log(nmax), math.log(nmax)+40, limit=200)[0]
    return Dt, tail, C

def absK(gr, h, N):
    """crude rigorous-type bound |<K>| <= dt^2 sum_ij |h_i||h_j||K_N(s_i,zbar_j)|/|den|."""
    from ll_kernel import batch_PN, vzeta
    from scipy.special import gamma as G
    ts = gr.ts; dt = gr.dt; nt = len(ts); SN = L.S_ser(N)
    hh = [np.abs(x) for x in h]
    sig = (gr.alpha, gr.beta); lags = np.arange(-(nt-1), nt)*dt
    tot = 0.0
    for a in (0,1):
        sa = sig[a]; s = sa+1j*ts
        for b in (0,1):
            sb = sig[b]; zc = sb-1j*ts
            w = sa+sb+1j*lags
            Nwz = np.abs(N**(-w))*SN*np.abs(vzeta(w))*np.abs(batch_PN(w, N))
            Kabs = Nwz*(np.abs(G(0.5-s))[:,None]*np.abs(G(w))[None,:]/np.abs(G(0.5+zc))[None,:]
                        + np.abs(G(0.5-zc))[None,:]*np.abs(G(w))[None,:]/np.abs(G(0.5+s))[:,None]
                        + np.abs(G(0.5-s))[:,None]*np.abs(G(0.5-zc))[None,:]/np.abs(G(1-w))[None,:])
            # conv of |h| with |h|
            C = np.convolve(hh[a], hh[b][::-1])
            tot += float(np.sum(C*Kabs))
    return tot*dt**2

def main():
    out = {"scan": [], "w0": []}
    for alpha in (0.10, 0.08, 0.06, 0.04):
        gr = Grid(alpha, T=10.0)
        g = np.exp(-(gr.ts)**2)
        h = [g, g]
        nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)); h=[x/nrm for x in h]
        t0=time.time()
        qP,_ = quadP(gr, h, p); qD,_,_ = quadD(gr, h, N); qK = quadK(gr, h, N)
        Dt, tail, C = Dbound(gr, h, nmax=3000) if alpha==0.06 else (None,None,None)
        ak = absK(gr, h, N) if alpha==0.06 else None
        mP = modelP(gr, h) if alpha==0.06 else None
        rec = dict(alpha=alpha, dt=gr.dt, P=qP, D=qD, K=qK, T=qP-qD-qK,
                   D_rig_upper=(Dt+tail) if Dt else None, D_trunc=Dt, K_abs_bound=ak, modelP=mP)
        out["scan"].append(rec)
        print(json.dumps(rec), flush=True)
    for w0 in (0.7, 1.0, 1.5, 2.0):
        alpha = 0.06; gr = Grid(alpha, T=10.0)
        g = np.exp(-(gr.ts/w0)**2)
        h = [g, g]
        nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)); h=[x/nrm for x in h]
        qP,_ = quadP(gr, h, p); qD,_,_ = quadD(gr, h, N); qK = quadK(gr, h, N)
        rec = dict(alpha=alpha, w0=w0, P=qP, D=qD, K=qK, T=qP-qD-qK)
        out["w0"].append(rec)
        print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(ROOT,"rig","s","scan.json"),"w"), indent=1)
    print("DONE", flush=True)

if __name__ == "__main__":
    main()
