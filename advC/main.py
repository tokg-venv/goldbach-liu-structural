"""advC/main.py -- task-61 core: direct spectral norm of T_N at N=14002.

Two configurations required by the task:
  (A) T=10, dt=0.1     (same config as the six-point baseline)
  (B) T=20, dt=0.05    (doubled T, halved dt)
Extra convergence probes (cheap): (T=10, dt=0.05), (T=20, dt=0.1).
The operator matrix M is saved for the optional direct bilinear <T v_g, v_f> check.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "advC"))
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import top as TOP

OUT = os.path.join(ROOT, "advC", "data")
os.makedirs(OUT, exist_ok=True)
N = 14002
Q_rig2_bg400 = 0.292150082372   # rig2 certified interval [0.292150082, 0.292150108]
Q_rig2_bg250 = 0.2919625726
delta_ref = 0.2864662937010112  # LC/SC delta_N(14002)

configs = [(10.0, 0.1), (20.0, 0.05), (10.0, 0.05), (20.0, 0.1)]
res = dict(N=N, delta=delta_ref, Q_bg400=Q_rig2_bg400, Q_bg250=Q_rig2_bg250, runs=[])
t0 = time.time()
for (T, dt) in configs:
    print("=" * 70, flush=True)
    print("N=%d  T=%g  dt=%g ..." % (N, T, dt), flush=True)
    out = TOP.build_T(N, alpha=1.0 / math.log(N), beta=0.125, T=T, dt=dt, use_LC_D=True)
    info = out["info"]
    info["ratio_delta"] = info["norm"] / delta_ref
    info["ratio_Q_bg400"] = info["norm"] / Q_rig2_bg400
    info["ratio_Q_bg250"] = info["norm"] / Q_rig2_bg250
    info["Q_over_norm_bg400"] = Q_rig2_bg400 / info["norm"]
    res["runs"].append(info)
    print(json.dumps({k: v for k, v in info.items() if k != "top_ev"}, indent=1), flush=True)
    print("  >>> ||T_N|| = %.8f   delta=%.8f   ratio=%.5f   Q(0.29215008)/||T|| = %.5f" %
          (info["norm"], delta_ref, info["ratio_delta"], info["Q_over_norm_bg400"]), flush=True)
    # save the operator matrix for the bilinear check
    np.savez_compressed(os.path.join(OUT, "M_N%d_T%g_dt%g.npz" % (N, T, dt)),
                        M=out["M"], ts=out["ts"], alpha=out["alpha"], beta=out["beta"],
                        norm=info["norm"], delta=delta_ref)

with open(os.path.join(OUT, "main.json"), "w") as f:
    json.dump(res, f, indent=1, ensure_ascii=False)
print("=" * 70, flush=True)
print("total %.1fs; saved advC/data/main.json" % (time.time() - t0), flush=True)
