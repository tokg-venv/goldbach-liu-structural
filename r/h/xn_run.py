
import numpy as np, math, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import xn_core as X

if __name__ == "__main__":
    out = {}
    cfgs = [(194, 97, 0.10, 40.0, 0.30), (194, 97, 0.06, 40.0, 0.30), (398, 199, 0.10, 40.0, 0.30)]
    for (N, p, alpha, T, dt) in cfgs:
        print(f"### build N={N} alpha={alpha} T={T} dt={dt}", flush=True)
        t0 = time.time()
        res = X.build_T(N, p, alpha, T=T, dt=dt)
        r = X.report(res)
        print(f"  build+report time {time.time()-t0:.1f}s", flush=True)
        # save matrix spectrum for the direct X_N determinant scan
        np.savez(os.path.join(os.path.dirname(os.path.abspath(__file__)), f"M_{N}_{alpha}.npz"),
                 s=res["s"], M=res["M"], ev=res["ev"], delta=res["delta"], alpha=alpha, N=N)
        out[f"{N}_{alpha}"] = r
    print(json.dumps(out, indent=1))
