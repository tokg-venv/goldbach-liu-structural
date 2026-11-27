"""w3/analyze.py -- merge T=10/T=20 scans, compute per-family failure density, h_crit, flips."""
import os, sys, json, math, glob
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
N0, N1 = 22028, 30000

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

def derive(rec):
    N = int(rec["N"]); SN = float(rec["SN"]); delta = float(rec["delta"]); norm = float(rec["normT"])
    logN = math.log(N); h = math.log(logN)
    eta = h * h * logN ** 3 / (N * SN)
    feasible = eta <= 0.25
    Theta = 1.0 / (2.0 * math.sqrt(eta * (1.0 - eta))) if feasible else float("nan")
    c = norm / delta; G = SN / delta; hcrit = G * tmax(c)
    rho = (c / Theta) if feasible else float("nan")
    d = dict(N=N, SN=SN, delta=delta, normT=norm, c=c, h=h, logN=logN, eta=eta,
             feasible=int(feasible), Theta=Theta, rho=rho, hcrit=hcrit, G=G,
             T=float(rec.get("T", 10.0)), dt=float(rec.get("dt", 0.1)))
    d.update(classify(N)); return d

def load_jsonl(paths):
    out = []
    for p in paths:
        if not os.path.exists(p): continue
        for line in open(p):
            line = line.strip()
            if not line: continue
            try: out.append(json.loads(line))
            except Exception: pass
    return out

def load_t10():
    t10 = {}; src = {}
    groups = [
        ("u1", [os.path.join(ROOT, "u1", "out", "scan_2p_full.jsonl")]),
        ("w1", sorted(glob.glob(os.path.join(ROOT, "w1", "out", "scan_w1_s*.jsonl")))),
        ("w3", sorted(glob.glob(os.path.join(ROOT, "w3", "out", "w3scan_s*.jsonl"))) +
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "scan_t10_s*.jsonl"))) +
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "other_s*.jsonl"))) +
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "ms_s*.jsonl")))),
    ]
    for tag, paths in groups:
        for r in load_jsonl(paths):
            N = int(r["N"])
            if not (N0 <= N <= N1): continue
            if N in t10: continue
            t10[N] = derive(r); src[N] = tag
    return t10, src

def load_t20():
    t20 = {}
    for r in load_jsonl([os.path.join(ROOT, "u1", "out", "recheck_T20_dt01.jsonl"),
                         os.path.join(ROOT, "u1", "out", "recheck_T20_dt005.jsonl")] +
                        sorted(glob.glob(os.path.join(ROOT, "w3", "out", "scan_t20_s*.jsonl"))) +
                        sorted(glob.glob(os.path.join(ROOT, "w3", "out", "scan_t20c_s*.jsonl")))):
        N = int(r["N"])
        if not (N0 <= N <= N1): continue
        t20.setdefault(N, []).append(derive(r))
    return t20

def famgroup(d):
    f = d["fam"]
    if f == "2p": return "2p"
    if f in ("2p^b", "2^a p", "2^a p^b"): return "MinS_rest"
    return "other"

def subfam(d):
    if d["fam"] == "2p": return "2p"
    if d["fam"] in ("2p^b", "2^a p", "2^a p^b"):
        return "MinS_4div" if d["a"] >= 2 else "MinS_2mod4"
    return "other_4div" if d["a"] >= 2 else "other_2mod4"

def list_all():
    return list(range(N0 if N0 % 2 == 0 else N0 + 1, N1 + 1, 2))

def list_minS():
    out = set(); pow2 = 1
    while 2 * pow2 <= N1:
        pow2 *= 2; p = 3
        while p * pow2 <= N1:
            if is_prime(p):
                q = p
                while q * pow2 <= N1:
                    N = q * pow2
                    if N0 <= N <= N1: out.add(N)
                    q *= p
            p += 2
    return sorted(out)

def totals():
    allN = list_all(); minS = list_minS(); minS_set = set(minS)
    two_p = [N for N in allN if N % 4 == 2 and is_prime(N // 2)]
    two_p_set = set(two_p)
    minS_rest = [N for N in minS if N not in two_p_set]
    other = [N for N in allN if N not in minS_set]
    return dict(all=len(allN), two_p=len(two_p), minS_rest=len(minS_rest), other=len(other),
                minS_4div=sum(1 for N in minS_rest if N % 4 == 0),
                minS_2mod4=sum(1 for N in minS_rest if N % 4 == 2),
                other_4div=sum(1 for N in other if N % 4 == 0),
                other_2mod4=sum(1 for N in other if N % 4 == 2))

def stats(rows):
    n = len(rows)
    if n == 0: return dict(n=0)
    fails = [d for d in rows if d["rho"] > 1.0]
    hc = [d["hcrit"] for d in rows]; rhos = sorted(d["rho"] for d in rows)
    imin = min(range(n), key=lambda i: rows[i]["hcrit"])
    imax = max(range(n), key=lambda i: rows[i]["rho"])
    return dict(n=n, n_fail=len(fails), fail_rate=len(fails) / n,
                min_hcrit=hc[imin], min_hcrit_N=rows[imin]["N"],
                max_rho=rhos[-1], max_rho_N=rows[imax]["N"],
                median_rho=rhos[n // 2] if n % 2 else 0.5 * (rhos[n // 2 - 1] + rhos[n // 2]),
                n_rho_gt_093=sum(1 for d in rows if d["rho"] > 0.93),
                n_rho_gt_096=sum(1 for d in rows if d["rho"] > 0.96),
                n_rho_gt_0985=sum(1 for d in rows if d["rho"] > 0.985))

def compute():
    t10, src = load_t10(); t20 = load_t20(); tot = totals()
    rows = list(t10.values())
    groups = {g: stats([d for d in rows if famgroup(d) == g]) for g in ["2p", "MinS_rest", "other"]}
    sub = {s: stats([d for d in rows if subfam(d) == s]) for s in
           ["2p", "MinS_4div", "MinS_2mod4", "other_4div", "other_2mod4"]}
    scanned = {g: sum(1 for d in rows if famgroup(d) == g) for g in ["2p", "MinS_rest", "other"]}
    cov = dict(two_p="%d/%d" % (scanned["2p"], tot["two_p"]),
               MinS_rest="%d/%d" % (scanned["MinS_rest"], tot["minS_rest"]),
               other="%d/%d" % (scanned["other"], tot["other"]),
               MinS_4div="%d/%d" % (sub["MinS_4div"]["n"], tot["minS_4div"]),
               MinS_2mod4="%d/%d" % (sub["MinS_2mod4"]["n"], tot["minS_2mod4"]),
               other_4div="%d/%d" % (sub["other_4div"]["n"], tot["other_4div"]),
               other_2mod4="%d/%d" % (sub["other_2mod4"]["n"], tot["other_2mod4"]))
    t20cmp = []
    for N, lst in t20.items():
        if N not in t10: continue
        d10 = t10[N]; best = max(lst, key=lambda d: d["c"])
        t20cmp.append(dict(N=N, fam=famgroup(d10), sub=subfam(d10), c10=d10["c"], rho10=d10["rho"],
                           c20=best["c"], rho20=best["rho"], T=best["T"], dt=best["dt"],
                           ratio=best["c"] / d10["c"], fail10=d10["rho"] > 1.0, fail20=best["rho"] > 1.0))
    flips_p2f = [x for x in t20cmp if (not x["fail10"]) and x["fail20"]]
    flips_f2p = [x for x in t20cmp if x["fail10"] and (not x["fail20"])]
    failures = sorted([d for d in rows if d["rho"] > 1.0], key=lambda d: -d["rho"])
    bins = [(22028, 23000), (23000, 24000), (24000, 25000), (25000, 26000),
            (26000, 27000), (27000, 28000), (28000, 29000), (29000, 30001)]
    density = []
    for (lo, hi) in bins:
        for g in ["2p", "MinS_rest", "other", "ALL"]:
            rr = [d for d in rows if lo <= d["N"] < hi and (g == "ALL" or famgroup(d) == g)]
            nf = sum(1 for d in rr if d["rho"] > 1.0)
            density.append(dict(lo=lo, hi=hi, group=g, n=len(rr), n_fail=nf,
                                rate=(nf / len(rr)) if rr else None))
    # T=20 per-family rates (on the T=20 subsample)
    g20 = {}
    for g in ["2p", "MinS_rest", "other"]:
        rr = [x for x in t20cmp if x["fam"] == g]
        g20[g] = dict(n=len(rr), n_fail=sum(1 for x in rr if x["fail20"]),
                      fail_rate=(sum(1 for x in rr if x["fail20"]) / len(rr)) if rr else None)
    out = dict(N0=N0, N1=N1, totals=tot, scanned=scanned, coverage=cov, groups=groups, subfam=sub,
               failures=failures, t20_comparison=t20cmp, t20_groups=g20,
               flips_pass2fail=flips_p2f, flips_fail2pass=flips_f2p, density=density,
               source_counts={k: sum(1 for N, s in src.items() if s == k) for k in set(src.values())},
               n_scanned=len(rows), n_t20=len(t20))
    return out

def write_md(out):
    L = []
    L.append("# w3 failure-density tables (auto-generated)\n")
    L.append("n_scanned(T=10)=%d  n_T20=%d\n" % (out["n_scanned"], out["n_t20"]))
    L.append("## Coverage (full-config)\n")
    for k, v in out["coverage"].items(): L.append("- %s: %s" % (k, v))
    L.append("\n## Groups (T=10)\n")
    L.append("| group | n | fails | rate | min hcrit | argmin N | max rho | argmax N |")
    L.append("|---|---|---|---|---|---|---|---|")
    for g, s in out["groups"].items():
        if s["n"] == 0: continue
        L.append("| %s | %d | %d | %.2f%% | %.4f | %d | %.4f | %d |" % (
            g, s["n"], s["n_fail"], 100 * s["fail_rate"], s["min_hcrit"], s["min_hcrit_N"], s["max_rho"], s["max_rho_N"]))
    L.append("\n## Subfamilies (T=10)\n")
    L.append("| subfam | n | fails | rate | min hcrit | max rho |")
    L.append("|---|---|---|---|---|---|")
    for s_, s in out["subfam"].items():
        if s["n"] == 0: continue
        L.append("| %s | %d | %d | %.2f%% | %.4f | %.4f |" % (s_, s["n"], s["n_fail"], 100 * s["fail_rate"], s["min_hcrit"], s["max_rho"]))
    L.append("\n## T=20 comparison (n=%d)\n" % len(out["t20_comparison"]))
    if out["t20_comparison"]:
        rat = sorted(x["ratio"] for x in out["t20_comparison"])
        L.append("- ratio c20/c10: mean %.4f median %.4f min %.4f max %.4f" % (
            sum(rat) / len(rat), rat[len(rat) // 2], rat[0], rat[-1]))
        L.append("- pass->fail flips: %d ; fail->pass flips: %d" % (
            len(out["flips_pass2fail"]), len(out["flips_fail2pass"])))
        for x in out["flips_pass2fail"]:
            L.append("  - N=%d rho10=%.4f rho20=%.4f ratio=%.4f" % (x["N"], x["rho10"], x["rho20"], x["ratio"]))
        for g, s in out["t20_groups"].items():
            L.append("- T=20 group %s: n=%d fails=%d rate=%s" % (
                g, s["n"], s["n_fail"], ("%.1f%%" % (100 * s["fail_rate"])) if s["fail_rate"] is not None else "-"))
    L.append("\n## Density by N bin (T=10)\n")
    L.append("| bin | group | n | fails | rate |")
    L.append("|---|---|---|---|---|")
    for x in out["density"]:
        if x["n"] == 0: continue
        L.append("| [%d,%d) | %s | %d | %d | %s |" % (x["lo"], x["hi"], x["group"], x["n"], x["n_fail"],
                                                     ("%.1f%%" % (100 * x["rate"])) if x["rate"] is not None else "-"))
    return "\n".join(L) + "\n"

def main():
    out = compute()
    os.makedirs(os.path.join(ROOT, "w3", "out"), exist_ok=True)
    json.dump(out, open(os.path.join(ROOT, "w3", "out", "analysis.json"), "w"), indent=1)
    md = write_md(out)
    open(os.path.join(ROOT, "w3", "out", "density.md"), "w").write(md)
    print(md)

if __name__ == "__main__":
    main()
