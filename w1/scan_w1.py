"""w1/scan_w1.py -- resume-safe homogeneous-family scanner for cbar = ||T_N||/delta_N.

Usage: scan_w1.py <targets.txt> <out.jsonl> <T> <dt> <shard> <nshard>
Targets: one integer N per line. Shard k of K processes indices i with i % K == k
(targets pre-shuffled by gen_targets.py so both shards span the same N range).
Env thread limits are set before numpy import (resource discipline).
"""
import os
for v in ["OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"]:
    os.environ[v] = "1"
import sys, math, json, time, resource
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import genchar as GC

def peak_mb():
    v = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return v / 1048576.0 if v > 1e8 else v / 1024.0

def main():
    tfile, out, T, dt, shard, nshard = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    Ns = [int(x) for x in open(tfile) if x.strip()]
    todo = [N for i, N in enumerate(Ns) if i % nshard == shard]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try: done.add(json.loads(line)["N"])
            except Exception: pass
    todo = [N for N in todo if N not in done]
    print("targets=%d shard=%d/%d todo=%d T=%g dt=%g out=%s" % (len(Ns), shard, nshard, len(todo), T, dt, out), flush=True)
    t_start = time.time()
    with open(out, "a") as f:
        for i, N in enumerate(todo):
            t0 = time.time()
            try:
                r = GC.build_M(int(N), T=T, dt=dt)
            except Exception as e:
                print("N=%d FAIL %r" % (N, e), flush=True); continue
            el = time.time() - t0
            logN = math.log(N); h = math.log(logN)
            SN = r["SN"]; delta = r["delta"]; norm = r["norm"]
            eta = h * h * logN**3 / (N * SN)
            rec = dict(N=int(N), SN=SN, delta=delta, normT=norm, c=norm / delta,
                       T=T, dt=dt, phiN=r["phiN"], nch=r["nch"], herm=r["herm"],
                       secs=round(el, 3), peakMB=round(peak_mb(), 1))
            f.write(json.dumps(rec) + "\n"); f.flush()
            now = time.time(); rate = (now - t_start) / (i + 1)
            print("[%d/%d] N=%d nch=%d c=%.5f secs=%.2f peakMB=%.0f rate=%.2fs eta_rem=%.0fmin"
                  % (i + 1, len(todo), N, r["nch"], rec["c"], el, rec["peakMB"], rate, rate * (len(todo) - i - 1) / 60.0), flush=True)
    print("DONE %.0fs" % (time.time() - t_start), flush=True)

if __name__ == "__main__":
    main()
