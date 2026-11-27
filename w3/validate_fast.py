"""w3/validate_fast.py -- validate fastchar.build_M_fast against genchar.build_M (bit-level target 1e-9)."""
import os
for _v in ["OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"]:
    os.environ[_v] = "1"
import sys, time, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "w3")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import genchar as GC
import fastchar as FC

# representative N: 2p (1-D dims), 2p^b, 4p/8p (multi-D), other (multi-dim, many primes), minS a>=2
cases = [23328, 25600]
for N in cases:
    t0 = time.time(); a = GC.build_M(N, T=10, dt=0.1); ta = time.time() - t0
    t0 = time.time(); b = FC.build_M_fast(N, T=10, dt=0.1); tb = time.time() - t0
    rel = abs(a["norm"] - b["norm"]) / abs(a["norm"])
    print("N=%d phi=%d nch=%d  slow=%.2fs fast=%.2fs speedup=%.2fx  norm_slow=%.12f norm_fast=%.12f rel=%.2e %s" % (
        N, a["phiN"], a["nch"], ta, tb, ta / tb, a["norm"], b["norm"], rel,
        "OK" if rel < 1e-9 else "MISMATCH"), flush=True)
print("VALIDATE_DONE")
