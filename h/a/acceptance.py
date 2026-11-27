
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"s","c"), os.path.join(ROOT,"r","n"), os.path.join(ROOT,"sprint","C")]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import scan2p as SC
import fastcore as FC
import ncore as NC
OUT = os.path.join(ROOT, "h", "a", "data"); os.makedirs(OUT, exist_ok=True)
res = {}

# ---- 0) delta_N ledger
res["delta_30030"] = SC.delta_N(30030)
res["delta_expected"] = 0.4323102395875476

# ---- 1) six-point baseline reproduction (T=10, dt=0.1, alpha=1/log N)
base_spec = {2986:0.6210344102498262, 4006:0.5537733881197582, 10006:0.371648,
             14002:0.338172, 22054:0.28431455, 30030:0.348450}
rows = []
for N, ref in base_spec.items():
    ci = SC.char_data(N); r = SC.build_M(N, charinfo=ci)
    rows.append(dict(N=N, norm=r["norm"], ref=ref, reldiff=abs(r["norm"]-ref)/ref,
                     c=r["norm"]/r["delta"], delta=r["delta"], S=r["SN"]))
    print("base N=%6d mine=%.8f ref=%.8f reldiff=%.2e c=%.4f" % (N, r["norm"], ref, abs(r["norm"]-ref)/ref, r["norm"]/r["delta"]), flush=True)
res["baseline6"] = rows

# ---- 2) band-limited collapse test at N=2986 (corrected vs buggy)
N=2986; alpha=1.0/math.log(N); beta=0.125; T=10.0; dt=0.1
ts = np.arange(-T, T+1e-9, dt); nt=len(ts)
env = np.exp(-(ts/0.6)**2); u = env
v = np.zeros(2*nt, dtype=np.complex128); v[:nt]=u/math.sqrt(2.0); v[nt:]=u/math.sqrt(2.0); v/=np.linalg.norm(v)
d_fix = FC.build_fast(N, alpha, beta=beta, T=T, dt=dt, gmode="auto")
q_fix = abs(np.vdot(v, d_fix["M"]@v))
d_bug = NC.build_M(N, alpha, beta=beta, T=T, dt=dt)
q_bug = abs(np.vdot(v, d_bug["M"]@v))
print("bandlimit corrected=%.6e  buggy=%.6e (expect ~4e-4 vs 0.40)" % (q_fix, q_bug), flush=True)
res["bandlimit_collapse"] = dict(N=N, w=0.6, xi=0.0, corrected=float(q_fix), buggy=float(q_bug))

# ---- 3) D_N convention: manual p|N removal vs LC.D_N_grid(w,N) (must pass N directly)
N=30030; wtest = np.array([0.25+0j, 0.2+0.3j, 0.35-0.7j])
Ddirect = LC.D_N_grid(wtest, N)
Dmanual = FC.pieces_fast(wtest, N)[0]
res["D_convention"] = dict(N=N, w=[str(x) for x in wtest],
                           direct=[float(x) for x in Ddirect],
                           manual=[float(x) for x in Dmanual],
                           max_abs_diff=float(np.abs(Dmanual-Ddirect).max()))
print("D convention max diff = %.3e" % np.abs(Dmanual-Ddirect).max(), flush=True)

os.makedirs(OUT, exist_ok=True)
with open(os.path.join(OUT,"acceptance.json"),"w") as f: json.dump(res, f, indent=1, ensure_ascii=False)
print("saved acceptance.json", flush=True)
