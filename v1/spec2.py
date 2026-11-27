"""v1/spec2.py -- spectral (tau,tau') decomposition for each piece E,P,D,K and 2D band table."""
import sys, json, math
import numpy as np

def specmat(A, dt):
    nt = A.shape[0]
    H = np.fft.fft2(A)
    tau = 2*np.pi*np.fft.fftfreq(nt, d=dt)
    S = dt*dt/(nt*nt)*np.abs(H)**2
    return tau, S

def run(path, verbose=True):
    d=np.load(path); N=int(d["N"]); dt=float(d["dt"]); ts=d["ts"]; nt=len(ts)
    s=d["s"]; den=d["den"]
    out={}
    for name in ("E","P","D","K"):
        A=d[name]/den
        ia=np.arange(nt); ib=np.arange(nt,2*nt)
        S=0.0; tau=None
        for rr in (ia,ib):
            for cc in (ia,ib):
                tau,Sb=specmat(A[np.ix_(rr,cc)], dt)
                S=S+Sb
        I=float(S.sum())
        TA1,TA2=np.meshgrid(tau,tau,indexing="ij")
        rec=dict(I=I)
        for Delta in (1.0,2.0,4.0):
            b=np.floor((tau+50.0)/Delta).astype(np.int64)
            rec[f"diag{Delta}"]=float(S[b[:,None]==b[None,:]].sum()/I)
        Xi=math.log(N/2)
        rec["both_bandlim"]=float(S[(np.abs(TA1)<Xi)&(np.abs(TA2)<Xi)].sum()/I)
        rec["one_bandlim"]=float(S[(np.abs(TA1)<Xi)^(np.abs(TA2)<Xi)].sum()/I)
        rec["both_high"]=float(S[(np.abs(TA1)>=Xi)&(np.abs(TA2)>=Xi)].sum()/I)
        edges=[0,2,4,6,7.31,8.5,10,12,16]
        tab=np.zeros((len(edges)-1,len(edges)-1))
        for i,(lo,hi) in enumerate(zip(edges[:-1],edges[1:])):
            m1=(np.abs(tau)>=lo)&(np.abs(tau)<hi)
            for j,(lo2,hi2) in enumerate(zip(edges[:-1],edges[1:])):
                m2=(np.abs(tau)>=lo2)&(np.abs(tau)<hi2)
                tab[i,j]=S[np.ix_(m1,m2)].sum()/I
        rec["tab"]=tab.tolist(); rec["edges"]=edges
        out[name]=rec
        if verbose:
            print(name, f"I={I:.4f}", "diag1/2/4=", [round(rec[k],4) for k in ("diag1.0","diag2.0","diag4.0")],
                  "bothBL/oneBL/bothH=", [round(rec[k],4) for k in ("both_bandlim","one_bandlim","both_high")], flush=True)
    return out, d

if __name__=="__main__":
    path=sys.argv[1]
    out,d=run(path)
    print()
    for name in ("E","P","D","K"):
        print("="*20, name, "I=",out[name]["I"])
        edges=out[name]["edges"]; tab=np.array(out[name]["tab"])
        print("|tau|\\|tau'| " + " ".join(f"[{edges[j]},{edges[j+1]})" for j in range(len(edges)-1)))
        for i in range(len(edges)-1):
            print(f"[{edges[i]},{edges[i+1]})".ljust(16), " ".join(f"{tab[i,j]*100:7.2f}" for j in range(len(edges)-1)))
    json.dump(out, open("v1/spec2.json","w"), indent=1, default=float)
