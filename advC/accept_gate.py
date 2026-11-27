"""advC/accept_gate.py -- re-evaluate the three gates rigorously from saved data.

Why this file exists (honest record):
  The first run of advC/accept.py used (i) an over-strict Gate-A tolerance that
  ignored the explicit C_2 tail bound, and (ii) six-point reference values taken
  from h2/b instead of the canonical h4/h5/h7/h9 values quoted in the task.
  Both were bookkeeping issues, not pipeline issues.  This script re-evaluates
  the same computed numbers against the correct references and the *rigorous*
  C_2 interval, without recomputing any operator (results unchanged).

Also patches nothing in the data: it only certifies.
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "advC"))
import numpy as np
import top as TOP

OUT = os.path.join(ROOT, "advC", "data")
acc = json.load(open(os.path.join(OUT, "accept.json")))
res = {}

# ---------------- Gate A: delta_N(30030) with rigorous C_2 interval
P = 10_000_000
sieve = np.ones(P + 1, bool); sieve[:2] = False
for i in range(2, int(P ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
pr = np.nonzero(sieve)[0]; pr = pr[pr > 2].astype(np.float64)
logC_trunc = float(np.sum(np.log1p(-1.0 / (pr - 1.0) ** 2)))
tail_hi = 1.0 / (P - 1.0) + 1.0 / (P - 1.0) ** 2
C2_lo = math.exp(logC_trunc) * (1.0 - tail_hi - 2.0 * tail_hi ** 2)
C2_hi = math.exp(logC_trunc)
C2_mid = 0.5 * (C2_lo + C2_hi)
delta_30030_lo = TOP.delta_own(30030, C2_lo)
delta_30030_hi = TOP.delta_own(30030, C2_hi)
delta_14002_lo = TOP.delta_own(14002, C2_lo)
delta_14002_hi = TOP.delta_own(14002, C2_hi)
target = 0.4323102395875476
gateA = (delta_30030_lo <= target <= delta_30030_hi)
print("GATE A (rigorous interval from independent C_2)")
print("  C_2 in [%.16f, %.16f]  (own truncation to p<=1e7 + tail bound %.1e)" % (C2_lo, C2_hi, tail_hi))
print("  delta_30030 in [%.16f, %.16f]  target=%.16f -> inside=%s" %
      (delta_30030_lo, delta_30030_hi, target, gateA))
print("  delta_14002 in [%.16f, %.16f]  (LC/SC value %.16f)" % (delta_14002_lo, delta_14002_hi, acc["delta"]["delta_14002_LC"]))
res["gateA"] = dict(pass_=bool(gateA), C2_interval=[C2_lo, C2_hi], tail_bound=tail_hi,
                    delta_30030_interval=[delta_30030_lo, delta_30030_hi], target=target,
                    delta_14002_interval=[delta_14002_lo, delta_14002_hi],
                    delta_30030_LC=acc["delta"]["delta_30030_LC"],
                    delta_14002_LC=acc["delta"]["delta_14002_LC"])

# ---------------- Gate B: canonical six-point baseline
canon = {2986: 0.6210324, 4006: 0.5537707, 10006: 0.3716477,
         14002: 0.3381716, 22054: 0.2843344, 30030: 0.3484498}
rows = []
for r in acc["baseline6"]:
    Nn = r["N"]; mine = r["norm"]; ref = canon[Nn]
    reld = abs(mine - ref) / ref
    rows.append(dict(N=Nn, mine=mine, canon=ref, reldiff=reld))
    print("  N=%6d  mine=%.8f  canonical=%.7f  reldiff=%.2e" % (Nn, mine, ref, reld))
maxrel = max(r["reldiff"] for r in rows)
gateB = maxrel < 1e-5
print("  max reldiff %.2e  GATE B: %s" % (maxrel, "PASS" if gateB else "FAIL"))
res["gateB"] = dict(pass_=bool(gateB), rows=rows, max_reldiff=maxrel)

# ---------------- Gate C
bl = acc["bandlimit"]
gateC = (3e-4 < bl["q_corrected"] < 6e-4) and (0.2 < bl["q_buggy"] < 0.6)
print("GATE C  corrected q=%.6e (expect ~4.3e-4), buggy q=%.6e (expect ~0.40) -> %s" %
      (bl["q_corrected"], bl["q_buggy"], "PASS" if gateC else "FAIL"))
res["gateC"] = dict(pass_=bool(gateC), **bl)

res["all_pass"] = bool(gateA and gateB and gateC)
with open(os.path.join(OUT, "accept_final.json"), "w") as f:
    json.dump(res, f, indent=1, ensure_ascii=False)
print("ALL GATES PASS:", res["all_pass"])
print("saved advC/data/accept_final.json")
