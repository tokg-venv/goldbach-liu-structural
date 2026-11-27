"""u1/proxytest.py -- calibrate cheap proxy configs against full-config cbar."""
import sys, os, math, time, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1")]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import genchar as GC

# reference full-config cbar (h2/c combined.csv dt<=0.2 + validated baselines)
REF = {2986:0.62103/0.47611675792807573, 4006:0.55377/0.43387125643192986,
       10006:0.37165/0.3211510224232691, 14002:0.33817/0.2864662937010112,
       22054:0.28433/0.24473584681064955, 30030:0.34845/0.4323102395875476,
       22746:0.82074, 23254:1.28223, 24098:1.24638, 26374:1.27481, 28922:1.18856}

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "timing"
    if mode == "timing":
        N = 22054
        for (T, dt) in [(10,0.1),(10,0.5),(5,0.2),(5,0.1),(2,0.5),(2,0.2)]:
            t0 = time.time(); r = GC.build_M(N, T=T, dt=dt); el = time.time()-t0
            print("N=%d T=%g dt=%g n=%d -> c=%.5f [%.2fs]" % (N, T, dt, r["nch"]*0+2*len(np.arange(-T,T+1e-9,dt)), r["norm"]/r["delta"], el), flush=True)
    elif mode == "refs":
        out = {}
        for (T, dt) in [(10,0.5),(5,0.2),(2,0.5)]:
            cs = {}
            for N in REF:
                r = GC.build_M(N, T=T, dt=dt)
                cs[N] = r["norm"]/r["delta"]
            out["T%d_dt%g"%(T,dt)] = cs
            # spearman vs REF
            import numpy as np
            ks = sorted(REF)
            a = np.array([REF[k] for k in ks]); b = np.array([cs[k] for k in ks])
            ra = np.argsort(np.argsort(a)); rb = np.argsort(np.argsort(b))
            rho = float(np.corrcoef(ra, rb)[0,1])
            rel = float(np.max(np.abs(b-a)/a)); meanrel = float(np.mean((b-a)/a))
            print("config T=%g dt=%g: spearman=%.4f  maxrel=%.3f meanrel=%+.3f" % (T, dt, rho, rel, meanrel))
            for k in ks: print("   N=%d full=%.4f proxy=%.4f rel=%+.4f" % (k, REF[k], cs[k], (cs[k]-REF[k])/REF[k]))
            print(flush=True)
        json.dump(out, open(os.path.join(ROOT,"u1","out","proxytest.json"),"w"), indent=1)
