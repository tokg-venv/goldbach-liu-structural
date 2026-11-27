import sys, os, json, math, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "s", "b"))
import numpy as np
import sb_core as S

OUT = os.path.join(ROOT, "r", "conflict", "data")
os.makedirs(OUT, exist_ok=True)

specs = sys.argv[1]
for part in specs.split(";"):
    if not part.strip():
        continue
    f = part.split(",")
    N, beta, T, dt, gmode, tag = f[:6]
    pipeline = f[6] if len(f) > 6 else "A"
    N = int(N); beta = float(beta); T = float(T); dt = float(dt)
    alpha = 1.0 / math.log(N)
    assert alpha < beta, (alpha, beta)
    t0 = time.time()
    d = S.build_M(N, alpha=alpha, beta=beta, T=T, dt=dt, gmode=gmode, pipeline=pipeline, verbose=True)
    ev = np.linalg.eigvalsh(d["M"])
    hs = float(np.sqrt((ev ** 2).sum()))
    nrm = float(np.abs(ev).max())
    delta = math.sqrt(d["SN"] / N) * math.log(N) ** 1.5
    res = dict(N=N, alpha=alpha, beta=beta, width=beta - alpha, T=T, dt=dt, gmode=gmode,
               pipeline=pipeline, SN=float(d["SN"]), delta=delta, normT=nrm, HS=hs,
               reff=hs ** 2 / nrm ** 2, herm=float(d["herm"]), ratio=nrm / delta,
               secs=round(time.time() - t0, 1),
               ev_abs_top=[float(x) for x in np.sort(np.abs(ev))[::-1][:8]])
    json.dump(res, open(os.path.join(OUT, "beta_%s.json" % tag), "w"), indent=1)
    print("RESULT " + json.dumps(res), flush=True)
print("ALLDONE", sys.argv[1], flush=True)
