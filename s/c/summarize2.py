
import sys, os, json, math, glob, collections
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import ll_core as LC

def load():
    recs = []
    for f in sorted(glob.glob(os.path.join(ROOT, "s", "c", "data", "scan_*.jsonl"))):
        for line in open(f):
            line = line.strip()
            if line: recs.append(json.loads(line))
    return recs

def thr_S(N, S, h=None):
    lN = math.log(N)
    hmax = math.sqrt(N*S/(4.0*lN**3))
    hh = 1.0 if h is None else h
    eta = hh*hh*lN**3/(N*S)
    if eta >= 1: return float("nan"), hmax, eta
    return S/(2.0*hh*math.sqrt(1.0-eta)), hmax, eta

def main():
    recs = [r for r in load() if r.get("ok")]
    perN = collections.defaultdict(dict)
    for r in recs:
        r["norm_true"] = r["norm"]*r["dt"]     # recorded raw = lambda(M)/dt
        perN[r["N"]][r["dt"]] = r
    out = []
    for N in sorted(perN):
        dts = perN[N]
        dt0 = min(dts)
        r = dts[dt0]
        t1, hmax, eta = thr_S(N, r["S"], 1.0)
        tlog, _, _ = thr_S(N, r["S"], max(math.log(math.log(N)), 1e-9))
        out.append(dict(N=N, dt=dt0, alpha=r["alpha"], S=r["S"], delta=r["delta"],
                        norm=r["norm_true"], R=r["norm_true"]/r["delta"],
                        thr_h1=t1, thr_hloglog=tlog, hmax=hmax))
    json.dump(out, open(os.path.join(ROOT,"s","c","data","summary.json"),"w"), indent=1)
    out.sort(key=lambda z: z["N"])
    print("=== %d distinct N ===" % len(out))
    print("%7s %6s %8s %8s %8s %7s %7s %7s" % ("N","dt","S","delta","norm","R_N","thr1","thrLL"))
    for rr in out:
        print("%7d %6.2f %8.4f %8.4f %8.4f %7.3f %7.4f %7.4f" % (rr["N"],rr["dt"],rr["S"],rr["delta"],rr["norm"],rr["R"],rr["thr_h1"],rr["thr_hloglog"]))
    norms = [rr["norm"] for rr in out]
    imin = norms.index(min(norms))
    print("\ncount=%d  min=%.4f (N=%d)  max=%.4f  mean=%.4f" % (len(norms),min(norms),out[imin]["N"],max(norms),sum(norms)/len(norms)))
    below = [rr for rr in out if rr["norm"] < 0.3]
    print("N with norm<0.3 : %d  -> %s" % (len(below), [(rr["N"],round(rr["norm"],3)) for rr in below]))
    belowt = [rr for rr in out if rr["norm"] < rr["thr_h1"]]
    print("N with norm<thr(h=1): %d  -> %s" % (len(belowt), [(rr["N"],round(rr["norm"],3),round(rr["thr_h1"],3)) for rr in belowt][:20]))
    # multi-dt
    print("\nmulti-dt checks:")
    for N in sorted(perN):
        if len(perN[N])>1:
            print("  N=%d  %s" % (N, ", ".join("dt=%.2f:%.4f"%(k,perN[N][k]["norm_true"]) for k in sorted(perN[N]))))
    # family fits: 2p only (nch = (N/2-1), i.e., N/2 prime)
    pr = set(int(p) for p in LC.primes_upto(200001))
    fam2p = [rr for rr in out if rr["N"]//2 in pr and rr["N"]%2==0]
    print("\n2p family (%d):" % len(fam2p))
    for rr in fam2p: print("  N=%6d norm=%.4f R=%.3f thr1=%.4f thrLL=%.4f" % (rr["N"],rr["norm"],rr["R"],rr["thr_h1"],rr["thr_hloglog"]))
    if len(fam2p)>=3:
        xs=[math.log(rr["N"]) for rr in fam2p]; ys=[math.log(rr["norm"]) for rr in fam2p]
        n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
        sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
        print("  2p log-log slope of norm vs N: %.3f" % sl)
    comp = [rr for rr in out if not (rr["N"]//2 in pr and rr["N"]%2==0)]
    if comp:
        xs=[math.log(rr["N"]) for rr in comp]; ys=[math.log(rr["norm"]) for rr in comp]
        n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
        sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
        print("  composite-m family (%d): log-log slope %.3f" % (len(comp), sl))
if __name__ == "__main__":
    main()
