"""u2/scan_u2.py -- extend the cbar=||T_N||/delta_N sample into [1e5,1e7] (task-72).

Paper-caliber pipeline: sprint/C/scan2p.build_M (same code path validated by s3
acceptance: delta_N(30030)=0.4323102395875476, six-point baseline PASS).
No new operator code; only the sampling design is new.

Usage:
  python u2/scan_u2.py --targets u2/data/targets_b1.txt --out u2/data/scan_u2.jsonl --jobs 9
targets file line:  N  dt  tag
"""
import os, sys, json, math, time, argparse
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import scan2p as SC


def run_one(arg):
    N, dt, tag = arg
    t0 = time.time()
    try:
        r = SC.build_M(int(N), dt=float(dt), T=10.0)
        rec = dict(N=int(N), dt=float(dt), T=10.0, S=float(r["SN"]),
                   delta=float(r["delta"]), norm=float(r["norm"]),
                   c=float(r["norm"] / r["delta"]), phi2=float(r["phi2"]),
                   nch=int(r["nch"]), herm=float(r["herm"]),
                   secs=round(time.time() - t0, 2), tag=tag, source="u2")
    except Exception as e:
        rec = dict(N=int(N), dt=float(dt), T=10.0, tag=tag, source="u2",
                   error=repr(e), secs=round(time.time() - t0, 2))
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--targets", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--order", default="cost_desc", choices=["file", "cost_desc"])
    a = ap.parse_args()
    targs = []
    for line in open(a.targets):
        line = line.split("#")[0].strip()
        if not line:
            continue
        parts = line.split()
        N = int(parts[0]); dt = float(parts[1]); tag = parts[2] if len(parts) > 2 else ""
        # rough cost ~ phi/2 * (dt==0.1 ? 1 : 0.55)
        nch_est = 0.25 * N
        cost = nch_est * (1.0 if dt <= 0.101 else 0.55)
        targs.append((cost, (N, dt, tag)))
    if a.order == "cost_desc":
        targs.sort(key=lambda x: -x[0])
    tasks = [t for _, t in targs]
    print("scan: %d targets, jobs=%d, out=%s" % (len(tasks), a.jobs, a.out), flush=True)
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    from multiprocessing import Pool
    done = 0
    with open(a.out, "a") as f, Pool(a.jobs) as pool:
        for rec in pool.imap_unordered(run_one, tasks):
            f.write(json.dumps(rec) + "\n"); f.flush()
            done += 1
            if "error" in rec:
                print("[%3d/%3d] N=%d dt=%g FAIL %s" % (done, len(tasks), rec["N"], rec["dt"], rec["error"]), flush=True)
            else:
                print("[%3d/%3d] N=%8d dt=%.2f c=%.5f S=%.4f nch=%6d %5.1fs"
                      % (done, len(tasks), rec["N"], rec["dt"], rec["c"], rec["S"], rec["nch"], rec["secs"]), flush=True)
    print("scan done", flush=True)


if __name__ == "__main__":
    main()
