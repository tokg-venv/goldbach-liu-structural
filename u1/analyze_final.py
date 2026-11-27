"""u1/analyze_final.py -- FINAL analysis for task-71 (h_crit framework)."""
import sys, os, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUTD = os.path.join(ROOT, "u1", "out")

def lnsf(x, mu, sig):
    if x <= 0: return 1.0
    return 0.5*math.erfc((math.log(x)-mu)/(sig*math.sqrt(2)))

def tmax(c):
    if c <= 1.0: return 0.5
    return math.sqrt(0.5*(1.0 - math.sqrt(1.0 - 1.0/(c*c))))

def Theta_of_eta(eta):
    return 1.0/(2.0*math.sqrt(eta*(1.0-eta)))

def load(fn):
    p = os.path.join(OUTD, fn); out = {}
    if not os.path.exists(p): return []
    for line in open(p):
        try:
            r = json.loads(line); out[int(r["N"])] = r
        except Exception: pass
    return [out[N] for N in sorted(out)]

def spearman(a, b):
    a = np.asarray(a); b = np.asarray(b)
    ra = np.argsort(np.argsort(a)); rb = np.argsort(np.argsort(b))
    return float(np.corrcoef(ra, rb)[0,1])

def G_of(N, SN):
    return math.sqrt(N*SN)/math.log(N)**1.5

def main():
    full = load("scan_2p_full.jsonl")
    rc20 = load("recheck_T20_dt01.jsonl")
    rc2005 = load("recheck_T20_dt005.jsonl")
    px_val = load("proxy_2p_validate.jsonl")
    px_min = load("proxy_minS_no2p.jsonl")
    px_other = load("proxy_other_sample.jsonl")
    res = dict(coverage=dict())
    print("== data ==")
    print("2p full-config scanned: %d/418" % len(full))
    print("T=20 dt=0.1 recheck %d ; T=20 dt=0.05 recheck %d ; proxy: val %d, minS_no2p %d, other %d" % (
        len(rc20), len(rc2005), len(px_val), len(px_min), len(px_other)))
    # ---------- h_crit on 2p full
    rows = []
    for r in full:
        N = r["N"]; SN = r["SN"]; c = r["c"]; hll = math.log(math.log(N))
        G = G_of(N, SN)
        hc = G*tmax(c)
        hlll = math.log(max(math.log(math.log(N)), 1e-9))
        eta_lll = hlll*hlll*math.log(N)**3/(N*SN)
        rows.append(dict(N=N, c=c, Theta=r["Theta"], rho=r["rho"], SN=SN, eta=r["eta"],
                         h_crit=hc, G=G, h_loglog=hll, ratio=hll/hc,
                         h_logloglog=hlll, eta_lll=eta_lll,
                         Theta_lll=Theta_of_eta(eta_lll) if eta_lll < 0.25 else float("inf")))
    hs = np.array([r["h_crit"] for r in rows])
    ratios = np.array([r["ratio"] for r in rows])
    print("\n== h_crit ==")
    print("min h_crit = %.4f @N=%d (c=%.4f, h_loglog=%.4f, ratio=%.4f)" % (
        hs.min(), rows[int(np.argmin(hs))]["N"], rows[int(np.argmin(hs))]["c"],
        rows[int(np.argmin(hs))]["h_loglog"], ratios.min()))
    print("median h_crit %.4f ; h_loglog/h_crit median %.4f max %.4f" % (np.median(hs), np.median(ratios), ratios.max()))
    fails_ll = [r for r in rows if r["rho"] > 1]
    print("(S)(h=loglogN) failures: %d/%d (%.1f%%)" % (len(fails_ll), len(rows), 100*len(fails_ll)/len(rows)))
    fail_lll = [r for r in rows if r["c"] > r["Theta_lll"]]
    print("(S)(h=logloglogN) failures: %d/%d ; eta_lll in [%.4f,%.4f], Theta_lll in [%.3f,%.3f], c_max %.3f" % (
        len(fail_lll), len(rows), min(r["eta_lll"] for r in rows), max(r["eta_lll"] for r in rows),
        min(r["Theta_lll"] for r in rows), max(r["Theta_lll"] for r in rows), max(r["c"] for r in rows)))
    print("\nfailure list (h=loglogN, T=10 dt=0.1):")
    for r in sorted(fails_ll, key=lambda r: -r["rho"]):
        print("  N=%-6d c=%.5f Theta=%.5f rho=%.4f h_crit=%.4f ratio=%.3f eta=%.4f" % (
            r["N"], r["c"], r["Theta"], r["rho"], r["h_crit"], r["ratio"], r["eta"]))
    # t3 model prediction
    mu2p, s2p = 0.1754, 0.1084
    pred2p = sum(lnsf(r["Theta"], mu2p, s2p) for r in rows)
    print("\nt3 model expected failures over scanned subset: %.1f (observed %d)" % (pred2p, len(fails_ll)))
    res["h_crit"] = dict(n=len(rows), min=float(hs.min()),
                         N_min=int(rows[int(np.argmin(hs))]["N"]), median=float(np.median(hs)),
                         n_fail_loglog=len(fails_ll), n_fail_logloglog=len(fail_lll),
                         pred2p=pred2p,
                         fail=[[r["N"], r["c"], r["Theta"], r["rho"], r["h_crit"]] for r in sorted(fails_ll, key=lambda r: -r["rho"])])
    # ---------- T=20 comparison
    print("\n== T=20 recheck table ==")
    comp = []
    for r in rows:
        N = r["N"]
        t20 = next((x for x in rc20 if x["N"] == N), None)
        t2005 = next((x for x in rc2005 if x["N"] == N), None)
        if t20 or t2005:
            tt = t2005 if t2005 else t20
            comp.append(dict(N=N, c10=r["c"], rho10=r["rho"], c20=tt["c"], rho20=tt["rho"],
                             ratio=tt["c"]/r["c"], dt=tt["dt"],
                             hc10=r["h_crit"], hc20=G_of(N, r["SN"])*tmax(tt["c"])))
    for d in sorted(comp, key=lambda d: -d["rho10"]):
        print("  N=%-6d c10=%.5f rho10=%.4f -> c20=%.5f rho20=%.4f ratio=%.4f dt=%.2f | hcrit10=%.3f hcrit20=%.3f" % (
            d["N"], d["c10"], d["rho10"], d["c20"], d["rho20"], d["ratio"], d["dt"], d["hc10"], d["hc20"]))
    if comp:
        rr = np.array([d["ratio"] for d in comp])
        print("T20/T10 c ratio: mean %.4f median %.4f std %.4f min %.4f max %.4f (n=%d)" % (
            rr.mean(), np.median(rr), rr.std(), rr.min(), rr.max(), len(rr)))
        # cross-classification
        flips_pass_to_fail = [d["N"] for d in comp if d["rho10"] <= 1 < d["rho20"]]
        flips_fail_to_pass = [d["N"] for d in comp if d["rho10"] > 1 >= d["rho20"]]
        print("classification flips: pass->fail %d %s ; fail->pass %d %s" % (
            len(flips_pass_to_fail), flips_pass_to_fail, len(flips_fail_to_pass), flips_fail_to_pass))
        res["T20"] = dict(n=len(comp), ratio_mean=float(rr.mean()), ratio_std=float(rr.std()),
                          ratio_min=float(rr.min()), ratio_max=float(rr.max()),
                          table=comp, flips_p2f=flips_pass_to_fail, flips_f2p=flips_fail_to_pass)
    # ---------- proxy validation
    print("\n== proxy T=5 dt=0.2 vs full T=10 dt=0.1 ==")
    fmap = {r["N"]: r["c"] for r in rows}
    pairs = [(r["N"], r["c"], fmap[r["N"]]) for r in px_val if r["N"] in fmap]
    if len(pairs) > 5:
        a = np.array([p[2] for p in pairs]); b = np.array([p[1] for p in pairs])
        print("paired n=%d Spearman=%.4f  proxy/full mean %.4f  max|rel| %.3f" % (
            len(pairs), spearman(a,b), np.mean(b/a), np.max(np.abs(b-a)/a)))
        true_order = [p[0] for p in sorted(pairs, key=lambda p: -p[2])]
        proxy_order = [p[0] for p in sorted(pairs, key=lambda p: -p[1])]
        for k in (5, 10, 20):
            if k <= len(pairs):
                print("  top-%d overlap true vs proxy: %d/%d" % (k, len(set(true_order[:k])&set(proxy_order[:k])), k))
        res["proxy_val"] = dict(n=len(pairs), spearman=spearman(a,b),
                                mean_ratio=float(np.mean(b/a)), max_rel=float(np.max(np.abs(b-a)/a)))
    for name, rr in (("minS_no2p", px_min), ("other_sample", px_other)):
        if not rr: continue
        c = np.array([r["c"] for r in rr]); Th = np.array([r["Theta"] for r in rr]); rho = c/Th
        hc = np.array([G_of(r["N"], r["SN"])*tmax(r["c"]) for r in rr])
        hll = np.array([math.log(math.log(r["N"])) for r in rr])
        # proxy c has -4% bias -> corrected failure count estimate (scale 1.042)
        rho_corr = rho*1.042
        print("\nproxy %s n=%d c median %.4f ; rho>1 raw=%d corr(%+4.2f%%)=%d ; rho>0.96 raw=%d ; min h_crit %.3f" % (
            name, len(rr), np.median(c), int((rho>1).sum()), 4.2, int((rho_corr>1).sum()),
            int((rho>0.96).sum()), hc.min()))
        res[name] = dict(n=len(rr), c_median=float(np.median(c)), n_rho_gt1=int((rho>1).sum()),
                         n_rho_gt1_corr=int((rho_corr>1).sum()), n_rho_gt096=int((rho>0.96).sum()),
                         min_hcrit=float(hc.min()))
    json.dump(res, open(os.path.join(OUTD, "analysis_final.json"), "w"), indent=2, default=str)
    print("\nwrote analysis_final.json")

if __name__ == "__main__":
    main()
