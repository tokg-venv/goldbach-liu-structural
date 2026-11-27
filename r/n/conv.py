"""Convergence study + N-dependence at fixed alpha, using r/h's validated xn_core.build_T."""
import sys, os, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "h"))
import numpy as np
import xn_core as XC

def run(N, p, alpha, T, dt, label=""):
    t0=time.time()
    d = XC.build_T(N, p, alpha, T=T, dt=dt, verbose=False)
    r = XC.report(d, show=4)
    ev = d["ev"]; amax = float(np.abs(ev).max())
    hs = float(np.sqrt((ev**2).sum()))
    print(f"{label:22s} N={N} a={alpha:.4f} T={T:5.1f} dt={dt:.4f} n={d['n']:5d} |dt| delta={d['delta']:.5f} "
          f"||T||={amax:.5f} R={amax/d['delta']:.4f} HS={hs:.3f} herr={d['asym']:.1e} [{time.time()-t0:.1f}s]", flush=True)
    return dict(N=N,p=p,alpha=alpha,T=T,dt=dt,n=d['n'],delta=d['delta'],norm=amax,R=amax/d['delta'],HS=hs,herr=d['asym'])

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "conv"
    if which == "conv":
        out=[]
        for (T,dt) in [(10,0.1),(10,0.05),(20,0.2),(20,0.1),(20,0.05),(40,0.2),(40,0.1)]:
            out.append(run(194,97,0.10,T,dt,"conv194"))
        print(json.dumps(out, indent=1))
    elif which == "ndep":
        out=[]
        for (N,p) in [(194,97),(398,199),(1202,601),(2402,1201)]:
            out.append(run(N,p,0.10,20.0,0.05,"ndep"))
        print(json.dumps(out, indent=1))
