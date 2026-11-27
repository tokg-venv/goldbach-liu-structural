
import sys, os, json, glob, csv, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
HERE = os.path.join(ROOT, "h", "a"); DATA = os.path.join(HERE, "data")
OUT = os.path.join(HERE, "analysis"); os.makedirs(OUT, exist_ok=True)

def load_jsonl():
    pts = []
    for f in sorted(glob.glob(os.path.join(DATA, "scan_*.jsonl"))):
        for line in open(f):
            line = line.strip()
            if line: 
                r = json.loads(line); r["src"] = os.path.basename(f); pts.append(r)
    # dedupe by (N, T, dt)
    dd = {}
    for r in pts: dd[(r["N"], r["T"], r["dt"])] = r
    return list(dd.values())

def load_results_csv():
    p = os.path.join(ROOT, "s", "c", "data", "results.csv")
    rows = []
    if os.path.exists(p):
        for r in csv.DictReader(open(p)):
            try:
                rows.append(dict(N=int(r["N"]), dt=float(r["dt"]), S=float(r["S"]),
                                 delta=float(r["delta"]), norm=float(r["norm"]), c=float(r["R_N"]),
                                 src="results.csv"))
            except Exception: pass
    return rows

def load_baseline6():
    p = os.path.join(DATA, "acceptance.json")
    if not os.path.exists(p): return []
    a = json.load(open(p))
    return [dict(N=r["N"], c=r["c"], norm=r["norm"], delta=r["delta"], S=r["S"],
                 dt=0.1, T=10.0, src="s/e baseline (reproduced)") for r in a.get("baseline6", [])]

def linfit(x, y):
    x = np.asarray(x, float); y = np.asarray(y, float); n = len(x)
    A = np.vstack([np.ones(n), x]).T
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    a, b = coef; res = y - A @ coef
    s2 = res @ res / max(n - 2, 1); Sxx = ((x - x.mean()) ** 2).sum()
    se = math.sqrt(s2 / Sxx) if Sxx > 0 else float("inf")
    return dict(a=float(a), b=float(b), se=float(se), n=int(n),
                sigma=float(math.sqrt(res @ res / max(n,1))), resid=res.tolist())

def summarize(tag, rows):
    c = np.array([r["c"] for r in rows]); N = np.array([r["N"] for r in rows], float)
    out = dict(tag=tag, n=len(rows), Nmin=float(N.min()), Nmax=float(N.max()),
               mean=float(c.mean()), std=float(c.std(ddof=1)) if len(c) > 1 else 0.0,
               cmin=float(c.min()), cmax=float(c.max()), range_rel=float((c.max()-c.min())/c.mean()))
    if len(rows) >= 3:
        f_lnN = linfit(np.log(N), c)
        f_llN = linfit(np.log(np.log(N)), c)
        out["fit_c_vs_lnN"] = f_lnN
        out["fit_c_vs_lnlnN"] = f_llN
        # log-log: ln c = ln A + beta ln N
        lc = np.log(c); lN = np.log(N)
        f_ll = linfit(lN, lc)
        out["loglog_slope"] = f_ll
        # binned means
        bins = [(0,1e4),(1e4,3e4),(3e4,1e5),(1e5,3e5),(3e5,1e6),(1e6,1e7)]
        bm = []
        for lo,hi in bins:
            sel = (N>=lo)&(N<hi)
            if sel.sum()>0: bm.append(dict(lo=lo, hi=hi, n=int(sel.sum()), mean_c=float(c[sel].mean())))
        out["binned"] = bm
    return out

def main():
    new = load_jsonl()
    res = {}
    # main family: 2p at T=10, dt=0.1 (new points); plus baseline6 2p points
    b6 = load_baseline6()
    b6_2p = [r for r in b6 if r["N"] != 30030]
    hi = [r for r in new if r.get("family")=="2p" and r["T"]==10.0 and r["dt"]==0.1]
    mid2p = [r for r in new if r["N"] in (39994,59978,90014,200006,300002,500014,700006,1000018) and r["T"]==10.0]
    # families
    sets = {}
    sets["2p_T10_dt01 (baseline6 + new)"] = b6_2p + [r for r in new if r["N"] in (39994,59978,90014,200006,300002,500014,700006,1000018) and r["T"]==10.0 and r["dt"]==0.1]
    sets["2p2_T10"] = [r for r in new if r.get("family")=="2p2" and r["T"]==10.0]
    sets["composite_T10"] = [r for r in new if r.get("family")=="composite" and r["T"]==10.0]
    sets["all_new_T10_dt01"] = [r for r in new if r["T"]==10.0 and r["dt"]==0.1]
    sets["T20_checks"] = [r for r in new if r["T"]==20.0]
    # previous external points from scan2p.csv
    prev = []
    p = os.path.join(ROOT, "sprint", "C", "scan2p.csv")
    if os.path.exists(p):
        for r in csv.DictReader(open(p)):
            try: prev.append(dict(N=int(r["N"]), c=float(r["c"]), norm=float(r["normT"]),
                                  delta=float(r["delta"]), S=float(r["S"]), dt=0.1, T=10.0,
                                  family=r["family"], src="sprint/C(pre-existing)"))
            except Exception: pass
    rc = load_results_csv()
    rc2p = [r for r in rc if abs(r["S"]-1.3204) < 0.002]
    summary = {}
    for k, rows in sets.items():
        if rows: summary[k] = summarize(k, rows)
    # combined 2p: baseline6 2p + new 2p + prev 2p
    comb = b6_2p + [r for r in sets["2p_T10_dt01 (baseline6 + new)"] if r.get("src","").startswith("scan_") or r.get("family")=="2p"] + [r for r in prev if r.get("family")=="2p"]
    # dedupe
    dd = {}
    for r in comb: dd[r["N"]] = r
    comb = list(dd.values())
    summary["2p_combined (incl. pre-existing)"] = summarize("2p_combined", comb)
    # 129-point ensemble context
    summary["results.csv 129pt (mixed dt)"] = summarize("129pt", rc)
    summary["results.csv 2p subset (S~1.32)"] = summarize("129pt_2p", rc2p)
    res["summary"] = summary
    res["points_new"] = new
    res["points_prev"] = prev
    # T-bias table
    res["T_bias"] = []
    for r in new:
        if r["T"] == 20.0:
            m = [q for q in new if q["N"]==r["N"] and q["T"]==10.0 and q["dt"]==r["dt"]]
            if m: res["T_bias"].append(dict(N=r["N"], c10=m[0]["c"], c20=r["c"],
                                            rel=(r["c"]-m[0]["c"])/m[0]["c"]))
    with open(os.path.join(OUT, "analysis.json"), "w") as f:
        json.dump(res, f, indent=1, ensure_ascii=False)
    # print human readable
    for k,v in summary.items():
        print("== %s ==" % k)
        print("   n=%d N=[%.0f,%.0f] mean=%.4f std=%.4f range=[%.4f,%.4f] rel_range=%.1f%%" %
              (v["n"], v["Nmin"], v["Nmax"], v["mean"], v["std"], v["cmin"], v["cmax"], 100*v["range_rel"]))
        if "loglog_slope" in v:
            f = v["loglog_slope"]
            print("   ln c = %.4f + (%.4f +- %.4f) ln N   [criterion (b): slope>0.1 -> falsify]" % (f["a"], f["b"], f["se"]))
            f2 = v["fit_c_vs_lnlnN"]
            print("   c = %.4f + (%.4f +- %.4f) lnlnN" % (f2["a"], f2["b"], f2["se"]))
            print("   binned:", [(int(b["lo"]), int(b["hi"]), b["n"], round(b["mean_c"],4)) for b in v["binned"]])
    print("== T bias ==", json.dumps(res["T_bias"]))
    print("== new points ==")
    for r in sorted(new, key=lambda x:(x["family"], x["N"], x["T"])):
        print("  %-10s N=%-8d T=%-4g dt=%g c=%.4f norm=%.6f S=%.4f t=%ss" %
              (r.get("family","?"), r["N"], r["T"], r["dt"], r["c"], r["norm"], r["S"], r.get("secs")))
    return res

if __name__ == "__main__":
    main()
