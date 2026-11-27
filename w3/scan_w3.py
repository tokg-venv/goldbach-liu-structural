"""w3/scan_w3.py -- resume-safe full-config scanner for w3 (fast batched engine by default).

Computes paper-convention cbar = ||T_N||/delta_N, Theta(eta), rho, h_crit for a list of N.

Usage: scan_w3.py <targets.txt> <out.jsonl> <T> <dt> <shard> <nshard> [maxpoints]

Engine: fastchar.build_M_fast (batched, validated == genchar.build_M to 1e-14 rel);
set W3_FAST=0 to fall back to genchar.build_M.
Thread discipline: OMP/MKL/OPENBLAS/VECLIB/NUMEXPR=1 before numpy import.
Writes one JSON line per point (flushed). Resume-safe: skips N already in out.
"""
import os
for _v in ["OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"]:
    os.environ[_v] = "1"
import sys, math, json, time, resource
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "w3")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import genchar as GC
import fastchar as FC

USE_FAST = os.environ.get("W3_FAST", "1") != "0"

def peak_mb():
    v = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return v / 1048576.0 if v > 1e8 else v / 1024.0

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def factor_odd(n):
    out = []; d = 3
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0: n //= d; e += 1
            out.append((d, e))
        d += 2
    if n > 1: out.append((n, 1))
    return out

def classify(N):
    a = 0; m = int(N)
    while m % 2 == 0:
        m //= 2; a += 1
    fo = factor_odd(m)
    p = b = None
    if len(fo) == 1:
        p, b = fo[0]
        if a == 1 and b == 1: fam = "2p"
        elif a == 1: fam = "2p^b"
        elif b == 1: fam = "2^a p"
        else: fam = "2^a p^b"
    else:
        fam = "other"
    return dict(a=a, oddpart=m, nopf=len(fo), p=p, b=b, fam=fam)

def tmax(c):
    if c <= 1.0: return 0.5
    return math.sqrt(0.5 * (1.0 - math.sqrt(max(0.0, 1.0 - 1.0 / (c * c)))))

def measure(N, T, dt):
    t0 = time.time()
    r = (FC.build_M_fast if USE_FAST else GC.build_M)(int(N), T=T, dt=dt)
    SN = r["SN"]; delta = r["delta"]; norm = r["norm"]
    logN = math.log(N); h = math.log(logN)
    eta = h * h * logN ** 3 / (N * SN)
    feasible = eta <= 0.25
    Theta = 1.0 / (2.0 * math.sqrt(eta * (1.0 - eta))) if feasible else float("nan")
    c = norm / delta
    G = SN / delta
    hcrit = G * tmax(c)
    rho = (c / Theta) if feasible else float("nan")
    cl = classify(N)
    return dict(N=int(N), SN=SN, delta=delta, normT=norm, c=c, h=h, logN=logN,
                eta=eta, feasible=int(feasible), Theta=Theta, rho=rho, hcrit=hcrit,
                G=G, T=T, dt=dt, phiN=r["phiN"], nch=r["nch"], herm=r["herm"],
                a=cl["a"], oddpart=cl["oddpart"], nopf=cl["nopf"], p=cl["p"], b=cl["b"],
                fam=cl["fam"], engine=("fast" if USE_FAST else "slow"),
                secs=round(time.time() - t0, 3), peakMB=round(peak_mb(), 1))

def main():
    tfile, out, T, dt = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4])
    shard = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    nshard = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    maxpts = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    Ns = [int(x) for x in open(tfile) if x.strip()]
    todo = [N for i, N in enumerate(Ns) if i % nshard == shard]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try: done.add(int(json.loads(line)["N"]))
            except Exception: pass
    todo = [N for N in todo if N not in done]
    if maxpts > 0: todo = todo[:maxpts]
    print("targets=%d shard=%d/%d todo=%d T=%g dt=%g maxpts=%d engine=%s out=%s" % (
        len(Ns), shard, nshard, len(todo), T, dt, maxpts, "fast" if USE_FAST else "slow", out), flush=True)
    t_start = time.time()
    with open(out, "a") as f:
        for i, N in enumerate(todo):
            try:
                rec = measure(N, T, dt)
            except Exception as e:
                print("N=%d FAIL %r" % (N, e), flush=True); continue
            f.write(json.dumps(rec) + "\n"); f.flush()
            now = time.time(); rate = (now - t_start) / (i + 1)
            print("[%d/%d] N=%d fam=%s nch=%d c=%.5f Theta=%.5f rho=%.4f hcrit=%.4f secs=%.1f peakMB=%.0f rate=%.2fs eta_rem=%.0fmin"
                  % (i + 1, len(todo), N, rec["fam"], rec["nch"], rec["c"], rec["Theta"], rec["rho"],
                     rec["hcrit"], rec["secs"], rec["peakMB"], rate, rate * (len(todo) - i - 1) / 60.0), flush=True)
    print("DONE %.0fs" % (time.time() - t_start), flush=True)

if __name__ == "__main__":
    main()
