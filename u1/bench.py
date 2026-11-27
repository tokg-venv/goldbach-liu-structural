"""u1/bench.py -- Step 0 benchmark: cost of ||T_N|| for one N (paper convention, scan2p pipeline)."""
import sys, os, math, time, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "r", "n")]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import scan2p as SC

NS = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [22054, 22050, 26026, 29002, 30030]
T = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
dt = float(sys.argv[3]) if len(sys.argv) > 3 else 0.1

for N in NS:
    t0 = time.time(); ci = SC.char_data(N); tcd = time.time()-t0
    t0 = time.time()
    r = SC.build_M(N, T=T, dt=dt, charinfo=ci)
    el = time.time()-t0
    base = {2986:0.62103, 4006:0.55377, 10006:0.37165, 14002:0.33817, 22054:0.28433, 30030:0.34845}
    print("N=%d phi=%d nch=%d T=%g dt=%g -> ||T||=%.6f delta=%.6f c=%.5f  char_data=%.2fs build=%.2fs%s" % (
        N, ci[3], r["nch"], T, dt, r["norm"], r["delta"], r["norm"]/r["delta"], tcd, el,
        ("  base=%.5f" % base[N]) if N in base else ""), flush=True)
