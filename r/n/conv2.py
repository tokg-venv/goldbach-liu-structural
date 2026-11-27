"""Scans: (A) beta/width dependence at fixed (N,alpha); (B) N-dependence at fixed alpha."""
import sys, os, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "h"))
import numpy as np
import xn_core as XC

def run(N, p, alpha, T, dt, beta=0.125, label=""):
    t0=time.time()
    d = XC.build_T(N, p, alpha, beta=beta, T=T, dt=dt, verbose=False)
    ev = d["ev"]; amax = float(np.abs(ev).max()); hs = float(np.sqrt((ev**2).sum()))
    print(f"{label:16s} N={N:6d} a={alpha:.5f} b={beta:.5f} T={T:5.1f} dt={dt:.4f} n={d['n']:5d} "
          f"delta={d['delta']:.5f} ||T||={amax:.5f} R={amax/d['delta']:.4f} HS={hs:.3f} [{time.time()-t0:.0f}s]", flush=True)
    return dict(N=N,p=p,alpha=alpha,beta=beta,T=T,dt=dt,n=d['n'],delta=d['delta'],norm=amax,R=amax/d['delta'],HS=hs)

if __name__ == "__main__":
    which = sys.argv[1]
    out=[]
    if which == "beta":
        for beta in [0.1005, 0.105, 0.125, 0.16, 0.25]:
            out.append(run(194, 97, 0.10, 10.0, 0.1, beta=beta, label="beta"))
    elif which == "ndep":
        for (N,p) in [(194,97),(398,199),(1202,601),(2402,1201)]:
            out.append(run(N, p, 0.10, 10.0, 0.1, label="ndep"))
    elif which == "T40":
        for (T,dt) in [(40,0.1),(40,0.2)]:
            out.append(run(194,97,0.10,T,dt,label="T40"))
    print(json.dumps(out, indent=1))
