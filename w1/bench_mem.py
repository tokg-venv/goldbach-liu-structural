import os
for v in ["OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","NUMEXPR_NUM_THREADS"]:
    os.environ[v] = "1"
import sys, math, time, json, resource
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C")]:
    if d not in sys.path: sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import genchar as GC

def peak_mb():
    v = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return v / 1048576.0 if v > 1e8 else v / 1024.0

# 9 benchmark Ns: all valid 2p (p prime), spanning the candidate range
cand = [22054, 26014, 30026, 36026, 40022, 50026, 60022, 90014, 120026]
for N in cand:
    p = N // 2
    assert N % 2 == 0 and LC.is_prime(p) if hasattr(LC, "is_prime") else True
for T, dt in [(10.0, 0.1), (10.0, 0.2), (20.0, 0.1)]:
    for N in cand:
        t0 = time.time()
        r = GC.build_M(int(N), T=T, dt=dt)
        el = time.time() - t0
        print(json.dumps(dict(N=N, phiN=r["phiN"], nch=r["nch"], T=T, dt=dt,
                              secs=round(el, 2), peakMB=round(peak_mb(), 1), c=round(r["norm"]/r["delta"], 6))), flush=True)
print("BENCH_DONE", flush=True)
