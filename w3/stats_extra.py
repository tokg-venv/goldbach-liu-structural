"""w3/stats_extra.py -- extra numbers for the w3 report: failure lists, T=20 corrections, predicted flips."""
import os, sys, json, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "w3"))
import analyze as A

t10, src = A.load_t10(); t20 = A.load_t20()
rows = list(t10.values())

# T=20 status map (prefer largest c)
t20best = {N: max(lst, key=lambda d: d["c"]) for N, lst in t20.items()}
ratio_mean = 1.0154
# predicted T=20 flip threshold under mean ratio
thr = 1.0 / ratio_mean

def fam(d): return A.famgroup(d)

out = {}
# per-family summary incl predicted flips
famstats = {}
for g in ["2p", "MinS_rest", "other"]:
    rr = [d for d in rows if fam(d) == g]
    fails = [d for d in rr if d["rho"] > 1.0]
    pred_flip = [d for d in rr if thr < d["rho"] <= 1.0]
    famstats[g] = dict(n=len(rr), n_fail=len(fails), rate=len(fails)/len(rr),
                       min_hcrit=min(d["hcrit"] for d in rr),
                       max_rho=max(d["rho"] for d in rr),
                       n_pred_flip=len(pred_flip),
                       pred_fail=len(fails)+len(pred_flip),
                       pred_rate=(len(fails)+len(pred_flip))/len(rr))
out["famstats"] = famstats

# 2p only: restrict to the 418
p2 = [d for d in rows if d["fam"] == "2p"]
out["two_p"] = dict(n=len(p2), n_fail=sum(1 for d in p2 if d["rho"] > 1.0),
                    min_hcrit=min(d["hcrit"] for d in p2),
                    max_rho=max(d["rho"] for d in p2))

# failures list with T=20 status
fails = sorted([d for d in rows if d["rho"] > 1.0], key=lambda d: -d["rho"])
fl = []
for d in fails:
    N = d["N"]
    t = t20best.get(N)
    fl.append(dict(N=N, fam=fam(d), sub=A.subfam(d), c=d["c"], Theta=d["Theta"], rho=d["rho"],
                   hcrit=d["hcrit"],
                   rho20=(t["rho"] if t else None), fail20=((t["rho"] > 1.0) if t else None)))
out["failures"] = fl

# T=20 sample details
tc = []
for N, t in t20best.items():
    if N in t10:
        d = t10[N]
        tc.append(dict(N=N, fam=fam(d), rho10=d["rho"], rho20=t["rho"], ratio=t["c"]/d["c"],
                       T=t["T"], dt=t["dt"], fail10=d["rho"] > 1.0, fail20=t["rho"] > 1.0))
out["t20_detail"] = sorted(tc, key=lambda x: -x["rho10"])
out["t20_ratio"] = dict(n=len(tc), mean=sum(x["ratio"] for x in tc)/len(tc),
                        min=min(x["ratio"] for x in tc), max=max(x["ratio"] for x in tc))

# hcrit quantiles per family
def q(v, p):
    v = sorted(v); k = (len(v)-1)*p; f = int(k); c = min(f+1, len(v)-1)
    return v[f] + (v[c]-v[f])*(k-f)
hq = {}
for g in ["2p", "MinS_rest", "other"]:
    hc = [d["hcrit"] for d in rows if fam(d) == g]
    hq[g] = dict(min=min(hc), q10=q(hc, 0.10), median=q(hc, 0.5), max=max(hc))
out["hcrit_quantiles"] = hq

# coverage
tot = A.totals()
sc = {g: sum(1 for d in rows if fam(d) == g) for g in ["2p", "MinS_rest", "other"]}
out["coverage"] = dict(totals=tot, scanned=sc)
out["n_scanned"] = len(rows)
out["n_t20"] = len(t20best)

json.dump(out, open(os.path.join(ROOT, "w3", "out", "stats_extra.json"), "w"), indent=1)

print("== family stats ==")
for g, s in famstats.items():
    print(g, {k: (round(v,4) if isinstance(v,float) else v) for k,v in s.items()})
print("\n== T=20 ratio ==", out["t20_ratio"])
print("\n== hcrit quantiles ==")
for g, s in hq.items(): print(g, {k: round(v,4) for k,v in s.items()})
print("\n== failures (T=10): n=%d ==" % len(fl))
for x in fl:
    print("%6d %-10s %-12s c=%.4f Theta=%.4f rho=%.4f hcrit=%.4f rho20=%s" % (
        x["N"], x["fam"], x["sub"], x["c"], x["Theta"], x["rho"], x["hcrit"],
        ("%.4f" % x["rho20"]) if x["rho20"] is not None else "-"))
print("\n== coverage ==", json.dumps(out["coverage"], indent=0))
