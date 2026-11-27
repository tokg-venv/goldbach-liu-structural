
"""s/c/summarize.py -- collect the many-N scan, compute thresholds, print tables."""
import sys, os, json, math, glob
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import ll_core as LC

def load():
    recs = []
    for f in sorted(glob.glob(os.path.join(ROOT, "s", "c", "data", "scan_*.jsonl"))):
        for line in open(f):
            line = line.strip()
            if parent := None: pass
            if line: recs.append(json.loads(line))
    return recs

def thr_S(N, S):
    lN = math.log(N)
    # h_max from eta<=1/4
    hmax = math.sqrt(N*S/(4.0*lN**3))
    eta = 1.0*lN**3/(N*S)
    return S/(2.0*math.sqrt(1.0-eta)) if eta < 1 else float("nan"), hmax, eta

def main():
    recs = [r for r in load() if r.get("ok")]
    # keep best (largest dt run -> use the finest available per N); here just group by (N,dt)
    by = {}
    for r in recs: by.setdefault((r["N"], r["dt"]), r)
    rows = [by[k] for k in sorted(by)]
    import collections
    perN = collections.defaultdict(dict)
    for r in rows: perN[r["N"]][r["dt"]] = r
    out = []
    for N in sorted(perN):
        dts = perN[N]
        dt0 = sorted(dts)[0]
        r = dts[dt0]
        thr_h1, hmax, eta = thr_S(N, r["S"])
        out.append(dict(N=N, dt=dt0, alpha=r["alpha"], S=r["S"], delta=r["delta"],
                        norm=r["norm"], R=r["norm"]/r["delta"],
                        thr_S_h1=thr_h1, hmax=hmax, eta=eta, nch=r["nch"]))
    js = os.path.join(ROOT, "s", "c", "data", "summary.json")
    json.dump(out, open(js, "w"), indent=1)
    print("=== %d distinct N (dt grouped) ===" % len(out))
    print("%7s %7s %9s %9s %9s %8s %8s" % ("N","alpha","S","delta","norm","R_N","thrS_h1"))
    for r in out:
        print("%7d %7.5f %9.5f %9.5f %9.5f %8.3f %8.4f" % (r["N"],r["alpha"],r["S"],r["delta"],r["norm"],r["R"],r["thr_S_h1"]))
    norms = [r["norm"] for r in out]
    print("\nstats: count=%d min=%.5f (N=%d) max=%.5f mean=%.5f" % (
        len(norms), min(norms), out[norms.index(min(norms))]["N"], max(norms), sum(norms)/len(norms)))
    below03 = [r for r in out if r["norm"] < 0.3]
    print("N with norm < 0.3: %d  %s" % (len(below03), [r["N"] for r in below03][:30]))
    # dt=0.4 vs 0.2 check
    both = [(N, dts) for N, dts in perN.items() if len(dts) > 1]
    print("\nmulti-dt N: %d" % len(both))
    for N, dts in sorted(both):
        s = ", ".join("dt=%.2f:%.5f" % (k, dts[k]["norm"]) for k in sorted(dts))
        print("  N=%d %s" % (N, s))

if __name__ == "__main__":
    main()
