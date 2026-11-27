"""advC/bonus_T40.py -- bonus convergence point T=40, dt=0.1 (same n=1602 as T=20/dt=0.05).

Purpose: separate T-truncation from dt-discretisation for ||T_N|| and provide a
higher-T operator for the direct bilinear check.
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "advC"))
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import top as TOP

OUT = os.path.join(ROOT, "advC", "data")
N = 14002; T = 40.0; dt = 0.1
delta_ref = 0.2864662937010112
out = TOP.build_T(N, alpha=1.0 / math.log(N), beta=0.125, T=T, dt=dt, use_LC_D=True)
info = out["info"]
info["ratio_delta"] = info["norm"] / delta_ref
print(json.dumps({k: v for k, v in info.items() if k != "top_ev"}, indent=1), flush=True)
print(">>> T=40/dt=0.1: ||T_N|| = %.8f  ratio=%.5f" % (info["norm"], info["ratio_delta"]), flush=True)
np.savez_compressed(os.path.join(OUT, "M_N%d_T%g_dt%g.npz" % (N, T, dt)),
                    M=out["M"], ts=out["ts"], alpha=out["alpha"], beta=out["beta"],
                    norm=info["norm"], delta=delta_ref)
fn = os.path.join(OUT, "bonus_T40.json")
json.dump(info, open(fn, "w"), indent=1, ensure_ascii=False)
print("saved", fn, flush=True)
