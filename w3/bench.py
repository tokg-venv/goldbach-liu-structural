"""w3/bench.py -- benchmark single-point cost/peak RSS at given T,dt on representative Ns."""
import os
for _v in ["OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"]:
    os.environ[_v] = "1"
import sys, math, time, json, resource
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import genchar as GC

def peak_mb():
    v = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return v / 1048576.0 if v > 1e8 else v / 1024.0

T = float(sys.argv[1]); dt = float(sys.argv[2]); Ns = [int(x) for x in sys.argv[3].split(",")]
for N in Ns:
    t0 = time.time()
    r = GC.build_M(N, T=T, dt=dt)
    print(json.dumps(dict(N=N, T=T, dt=dt, phiN=r["phiN"], nch=r["nch"],
                          secs=round(time.time() - t0, 2), peakMB=round(peak_mb(), 1),
                          c=round(r["norm"] / r["delta"], 6))), flush=True)
