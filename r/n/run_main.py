"""r/n/run_main.py -- R_N = ||T_N||/delta_N at the PAPER normalization alpha=alpha_N=1/log N."""
import sys, os, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import numpy as np, math
import ncore as NC

def one(N, alpha=None, beta=0.125, T=10.0, dt=0.1, gmode="direct", tag=""):
    if alpha is None: alpha = 1.0/math.log(N)
    t0 = time.time()
    d = NC.build_M(N, alpha, beta=beta, T=T, dt=dt, gmode=gmode, verbose=True)
    r = NC.report(d, tag=tag)
    r["secs"] = round(time.time()-t0, 1)
    return r

if __name__ == "__main__":
    mode = sys.argv[1]
    res = []
    if mode == "main":            # alpha = alpha_N at the task's N values
        for N in [int(x) for x in sys.argv[2].split(",")]:
            res.append(one(N, tag="aN"))
    elif mode == "T20":           # T-convergence check at paper alpha
        for N in [int(x) for x in sys.argv[2].split(",")]:
            res.append(one(N, T=20.0, tag="aN_T20"))
    elif mode == "fft":
        for N in [int(x) for x in sys.argv[2].split(",")]:
            res.append(one(N, gmode="fft2p", tag="aN_fft"))
    elif mode == "eulercheck":    # independent Euler route, same N
        for N in [int(x) for x in sys.argv[2].split(",")]:
            res.append(one(N, gmode="euler2p", tag="aN_eul"))
    elif mode == "fixed":         # fixed alpha control at the same N
        for N in [int(x) for x in sys.argv[2].split(",")]:
            res.append(one(N, alpha=0.10, tag="a0.10"))
    print("RESULT " + json.dumps(res))
