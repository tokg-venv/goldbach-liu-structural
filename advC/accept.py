"""advC/accept.py -- three acceptance gates BEFORE any claim (task-61).

Gate A: delta_N(30030) == 0.4323102395875476   (independent S(N) & C_2 implementation)
Gate B: six-point baseline ||T_N|| = 0.62103/0.55377/0.37165/0.33817/0.28433/0.34845
        (N = 2986/4006/10006/14002/22054/30030, T=10, dt=0.1, alpha=1/log N, beta=1/8)
Gate C: band-limited collapse low-frequency mode ~4.3e-4 at N=2986
        (corrected operator ~4.27e-4 vs buggy p=2 double subtraction ~0.40)
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "advC"))
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import scan2p as SC
import top as TOP

OUT = os.path.join(ROOT, "advC", "data")
os.makedirs(OUT, exist_ok=True)
res = {}
t_all = time.time()

# ---------------- Gate A: delta_N
print("=" * 70, flush=True)
print("GATE A: delta_N(30030) and independent delta_N implementation", flush=True)
C2v, C2lo, C2hi = TOP.C2_own(10_000_000)
print("  own C2 = %.16f  (interval [%.16f, %.16f], width %.2e)" % (C2v, C2lo, C2hi, C2hi - C2lo), flush=True)
print("  LC.C2  = %.16f  diff %.2e" % (LC.C2, abs(C2v - LC.C2)), flush=True)
d30030_own = TOP.delta_own(30030, C2v)
d30030_LC = SC.delta_N(30030)
d14002_own = TOP.delta_own(14002, C2v)
d14002_LC = SC.delta_N(14002)
print("  delta_30030: own=%.16f  LC=%.16f  target=0.4323102395875476  err=%.2e" %
      (d30030_own, d30030_LC, abs(d30030_own - 0.4323102395875476)), flush=True)
print("  delta_14002: own=%.16f  LC=%.16f  diff=%.2e" % (d14002_own, d14002_LC, abs(d14002_own - d14002_LC)), flush=True)
res["delta"] = dict(C2_own=C2v, C2_LC=LC.C2, C2_interval=[C2lo, C2hi],
                    delta_30030_own=d30030_own, delta_30030_LC=d30030_LC,
                    delta_30030_target=0.4323102395875476,
                    delta_14002_own=d14002_own, delta_14002_LC=d14002_LC)
gateA = abs(d30030_own - 0.4323102395875476) < 1e-9 and abs(d30030_LC - 0.4323102395875476) < 1e-12
print("  GATE A: %s" % ("PASS" if gateA else "FAIL"), flush=True)
res["gateA_pass"] = bool(gateA)

# ---------------- Gate C (cheap, do first): band-limited collapse at N=2986
print("=" * 70, flush=True)
print("GATE C: band-limited collapse mode (N=2986, T=10, dt=0.1)", flush=True)
N = 2986
al = 1.0 / math.log(N)
out = TOP.build_T(N, alpha=al, beta=0.125, T=10.0, dt=0.1, use_LC_D=True)
q_fix, v = TOP.bandlimit_test(out["M"], out["ts"], al, 0.125)
print("  corrected q = %.6e   (target ~4.3e-4)" % q_fix, flush=True)
import ncore as NC
dbug = NC.build_M(N, al, beta=0.125, T=10.0, dt=0.1)
Mb = dbug["M"]
q_bug = abs(np.vdot(v, Mb @ v))
print("  buggy     q = %.6e   (expect ~0.40)" % q_bug, flush=True)
gateC = (3e-4 < q_fix < 6e-4) and (0.2 < q_bug < 0.6)
print("  GATE C: %s" % ("PASS" if gateC else "FAIL"), flush=True)
res["bandlimit"] = dict(N=N, q_corrected=q_fix, q_buggy=float(q_bug))
res["gateC_pass"] = bool(gateC)
res["N2986_info"] = out["info"]

# ---------------- Gate B: six-point baseline
print("=" * 70, flush=True)
print("GATE B: six-point baseline ||T_N||, T=10, dt=0.1, alpha=1/log N, beta=1/8", flush=True)
base_spec = [(2986, 0.6210344102498262), (4006, 0.5537733881197582), (10006, 0.3716477),
             (14002, 0.3381716), (22054, 0.2843344), (30030, 0.3484498)]
rows = []
for (Nn, ref) in base_spec:
    if Nn == 2986:
        info = out["info"]
    else:
        rr = TOP.build_T(Nn, alpha=1.0 / math.log(Nn), beta=0.125, T=10.0, dt=0.1, use_LC_D=True)
        info = rr["info"]
    reld = abs(info["norm"] - ref) / ref
    print("  N=%6d  mine=%.8f  ref=%.8f  reldiff=%.2e  D(LC vs fast) rel=%.1e  t=%.1fs" %
          (Nn, info["norm"], ref, reld, info["D_LC_vs_fast_rel"], info["secs"]), flush=True)
    rows.append(dict(N=Nn, norm=info["norm"], ref=ref, reldiff=reld, info=info))
res["baseline6"] = rows
maxrel = max(r["reldiff"] for r in rows)
gateB = maxrel < 1e-5
print("  max reldiff = %.2e  GATE B: %s" % (maxrel, "PASS" if gateB else "FAIL"), flush=True)
res["gateB_pass"] = bool(gateB)
res["max_reldiff"] = maxrel

with open(os.path.join(OUT, "accept.json"), "w") as f:
    json.dump(res, f, indent=1, ensure_ascii=False)
print("=" * 70, flush=True)
print("ALL GATES: A=%s B=%s C=%s   total %.1fs" %
      (gateA, gateB, gateC, time.time() - t_all), flush=True)
print("saved advC/data/accept.json", flush=True)
