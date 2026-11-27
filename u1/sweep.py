"""u1/sweep.py -- dense scan of ||T_N||/delta_N over ALL even N in [e^10, 3e4].

Full configuration T=10, dt=0.1, beta=1/8, alpha=1/log N (same as the validated baselines).
General even N (incl. 4|N) via u1/genchar.py (validated in u1/validate.py).
Outputs u1/out/sweep.jsonl incrementally.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
if ROOT not in sys.path: sys.path.insert(0, ROOT)

OUT = os.path.join(ROOT, "u1", "out", "sweep.jsonl")

def h_of(N):
    return math.log(math.log(N))

def work(N):
    import sys, os, math, time
    sys.path.insert(0, os.path.join(ROOT, "u1"))
    import numpy as np
    import ll_core as LC
    import genchar as GC
    t0 = time.time()
    r = GC.build_M(int(N))
    SN = r["SN"]; delta = r["delta"]; norm = r["norm"]
    h = h_of(N)
    logN = math.log(N)
    eta = h*h*logN**3/(N*SN)
    feasible = eta <= 0.25
    Theta = 1.0/(2.0*math.sqrt(eta*(1.0-eta))) if feasible else float("nan")
    rec = dict(N=int(N), SN=SN, delta=delta, normT=norm, c=norm/delta, h=h,
               logN=logN, eta=eta, feasible=int(feasible), Theta=Theta,
               rho=(norm/delta)/Theta if feasible else float("nan"),
               phiN=r["phiN"], nch=r["nch"], herm=r["herm"], secs=time.time()-t0)
    return rec

if __name__ == "__main__":
    import multiprocessing as mp
    N0 = int(sys.argv[1]) if len(sys.argv) > 1 else 22028
    N1 = int(sys.argv[2]) if len(sys.argv) > 2 else 30000
    NW = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    Ns = list(range(N0 if N0 % 2 == 0 else N0+1, N1+1, 2))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    done = set()
    if os.path.exists(OUT):
        for line in open(OUT):
            try: done.add(json.loads(line)["N"])
            except Exception: pass
    todo = [N for N in Ns if N not in done]
    print("Ns %d..%d: %d evens, %d todo, %d workers" % (N0, N1, len(Ns), len(todo), NW), flush=True)
    t_start = time.time()
    with open(OUT, "a") as f, mp.Pool(NW) as pool:
        for i, rec in enumerate(pool.imap_unordered(work, todo, chunksize=1)):
            f.write(json.dumps(rec) + chr(10)); f.flush()
            if (i+1) % 50 == 0 or i < 5:
                el = time.time()-t_start
                print("[%d/%d] N=%d c=%.5f Theta=%.5f rho=%.4f  elapsed=%.0fs eta_rem=%.0fs" % (
                    i+1, len(todo), rec["N"], rec["c"], rec["Theta"], rec["rho"], el,
                    el/(i+1)*(len(todo)-i-1)), flush=True)
    print("DONE %.0fs" % (time.time()-t_start), flush=True)
