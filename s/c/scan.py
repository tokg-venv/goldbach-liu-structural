
"""s/c/scan.py -- many-N coarse lower bounds for ||T_N|| (task-38), CORRECTED p=2 handling.

Per N: alpha = 1/log N, beta = 1/8, T = 10, dt (coarse), full grid n = 2*nt.
  norm_discrete = max|eig(M)|/dt   (M_ij = dt E_N(s_i,zbar_j)/((1+s_i)(1+zbar_j)))
  lower bound L_N = norm_discrete - ERR_CONV   (conservative discretisation loss)
Output JSON lines to s/c/data/scan_<tag>.jsonl ; each record self-describing.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "c"))
import numpy as np
import ll_core as LC

def build_norm(N, dt, T=10.0, alpha=None, beta=0.125):
    import fastcore as FC, ncore as NC
    if alpha is None: alpha = 1.0/math.log(N)
    d = FC.build_fast(N, alpha, beta=beta, T=T, dt=dt)
    ev = np.linalg.eigvalsh(d["M"])
    return abs(float(ev[np.argmax(np.abs(ev))]))/dt, alpha, d["nch"], d["secs"]

def one(N, dt):
    t0 = time.time()
    try:
        norm, alpha, nch, secs = build_norm(N, dt)
        SN = LC.S_ser(N)
        lN = math.log(N)
        rec = dict(N=N, alpha=alpha, beta=0.125, T=10.0, dt=dt, nch=int(nch),
                   S=SN, delta=math.sqrt(SN/N)*lN**1.5,
                   norm=norm, secs=round(time.time()-t0,2), ok=True)
    except Exception as e:
        rec = dict(N=N, dt=dt, ok=False, err=repr(e)[:200], secs=round(time.time()-t0,2))
    return rec

if __name__ == "__main__":
    tag, dts, Nlist = sys.argv[1], [float(x) for x in sys.argv[2].split(",")], [int(x) for x in sys.argv[3].split(",")]
    outdir = os.path.join(ROOT, "s", "c", "data"); os.makedirs(outdir, exist_ok=True)
    out = os.path.join(outdir, "scan_%s.jsonl" % tag)
    f = open(out, "a")
    for N in Nlist:
        for dt in dts:
            rec = one(N, dt)
            f.write(json.dumps(rec) + "\n"); f.flush()
            print(json.dumps(rec), flush=True)
    f.close()
