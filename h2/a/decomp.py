
"""h2/a/decomp.py -- HS integral decomposition + Dirichlet-kernel reduction test."""
import sys, os, json, math, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "e"))
import numpy as np
import ncore as NC
import ncore_fix; ncore_fix.patch(NC)
import ll_core as LC

def decompose(N, alpha=None, beta=0.125, T=10.0, dt=0.2, save=None):
    t0=time.time()
    if alpha is None: alpha = 1.0/math.log(N)
    d = NC.build_M(N, alpha, beta=beta, T=T, dt=dt, gmode="direct", verbose=True, return_parts=True)
    M=d["M"]; s=d["s"]; nt=d["nt"]; delta=d["delta"]; SN=d["SN"]
    den = (1.0+s)[:,None]*np.conj(1.0+s)[None,:]
    E = M*den/dt
    def fro(A, denA): return float(dt*dt*np.sum(np.abs(A/denA)**2))
    def ip(A,B, denA): return float(dt*dt*np.sum((A/denA)*np.conj(B/denA)).real)
    P=d["P"]; D=d["D"]; K=d["K"]; denF=den
    res=dict(N=int(N), alpha=alpha, beta=beta, T=T, dt=dt, nt=int(nt), delta=delta, S=SN,
             I=fro(E,denF), IP=fro(P,denF), ID=fro(D,denF), IK=fro(K,denF),
             IPD=ip(P,D,denF), IPK=ip(P,K,denF), IDK=ip(D,K,denF),
             IPmD=fro(P-D,denF), IPKmD=ip(P-D,K,denF), herm=float(np.abs(M-M.conj().T).max()/np.abs(M).max()))
    res["check_I"]=res["IP"]+res["ID"]+res["IK"]-2*res["IPD"]-2*res["IPK"]+2*res["IDK"]
    ia=np.arange(nt); ib=np.arange(nt,2*nt)
    def blocks(A):
        out={}
        for nm,(r,c) in [("aa",(ia,ia)),("ab",(ia,ib)),("bb",(ib,ib))]:
            out[nm]=fro(A[np.ix_(r,c)], den[np.ix_(r,c)])
        return out
    res["blocks_E"]=blocks(E); res["blocks_P"]=blocks(P); res["blocks_D"]=blocks(D); res["blocks_K"]=blocks(K)
    ts=d["ts"]; Dm = s[:,None].imag - s[None,:].imag
    prof={}
    for name,A in [("E",np.abs(E/denF)**2),("P",np.abs(P/denF)**2),("D",np.abs(D/denF)**2),("K",np.abs(K/denF)**2)]:
        tot=A.sum()
        prof[name]=dict(frac=float(tot), dlt1=float(A[np.abs(Dm)<=1].sum()/tot),
                        dlt05=float(A[np.abs(Dm)<=0.5].sum()/tot),
                        dlt2=float(A[np.abs(Dm)<=2].sum()/tot),
                        far=float(A[np.abs(Dm)>2].sum()/tot))
    res["prof"]=prof
    # pointwise size distributions (|A/den|)
    q={}
    for name,A in [("E",E),("P",P),("D",D),("K",K)]:
        v=np.sqrt(np.abs(A/denF)).ravel()
        q[name]=dict(mean=float(v.mean()), med=float(np.median(v)), q90=float(np.quantile(v,0.9)), mx=float(v.max()))
    res["q"]=q
    res["I_over_d2"]=res["I"]/delta**2; res["HS_over_d"]=math.sqrt(res["I"])/delta
    res["secs"]=round(time.time()-t0,1)
    if save:
        np.savez_compressed(save, E=E, P=P, D=D, K=K, s=s, ts=ts, den=den, delta=delta, dt=dt, N=N)
    return res, d

def dk_formula(N, alpha, beta, T, X=2_000_000, ns=801):
    pr = LC.primes_upto(int(X)); pr = pr[pr>=2]
    ns_arr=[]; aa=[]
    for p0 in pr:
        p=float(p0); lp=math.log(p); nn=p
        while nn<=X:
            if (N % int(round(nn)))!=0:
                ns_arr.append(nn); aa.append(lp*lp)
            nn*=p
    ns_arr=np.array(ns_arr); aa=np.array(aa); lnn=np.log(ns_arr)
    print(f"  [DK] {len(ns_arr)} prime powers <= {X:.0e}", flush=True)
    ss = np.linspace(-2*T, 2*T, ns)
    h = lambda sig,t: 1.0/((1.0+sig)**2+t*t)
    tq = np.linspace(-T, T, 4001)
    out = 0.0
    for sig1 in (alpha, beta):
        for sig2 in (alpha, beta):
            base = aa*ns_arr**(-(1.0+sig1+sig2))
            hv2 = h(sig2, ss[:,None]-tq[None,:]); hv1 = h(sig1, tq)[None,:]
            valid = (np.abs(ss[:,None]-tq[None,:])<=T)
            w = np.trapezoid(hv1*hv2*valid, tq, axis=1)
            S = np.zeros(ns, dtype=np.complex128)
            for i0 in range(0,len(ns_arr),20000):
                sl = slice(i0,i0+20000)
                S += np.exp(-1j*np.outer(ss, lnn[sl])) @ base[sl]
            out += float(np.trapezoid(w*np.abs(S)**2, ss))
    return out

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv)>1 else "2986"
    Ns = [int(x) for x in which.split(",")]
    for N in Ns:
        tag = sys.argv[3] if len(sys.argv)>3 else ""
        res,d = decompose(N, save=(os.path.join(ROOT,"h2","a",f"parts_{N}{tag}.npz") if tag else None))
        print("JSON " + json.dumps(res), flush=True)
        if len(sys.argv)>2 and sys.argv[2]=="dk":
            t0=time.time()
            Id = dk_formula(N, res["alpha"], res["beta"], res["T"])
            print("DKJSON " + json.dumps(dict(N=N, I_D_matrix=res["ID"], I_D_formula=Id,
                  ratio=Id/res["ID"], secs=round(time.time()-t0,1))), flush=True)
