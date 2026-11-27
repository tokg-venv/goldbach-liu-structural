"""u1/analyze.py -- analysis of the dense sweep (u1/out/sweep.jsonl).

Produces u1/out/analysis.json with:
  * coverage, cbar distribution (all evens / N=2p subset / 4|N subset)
  * failure set under h=loglog N with rho=cbar/Theta
  * comparison with t3's model predicted failure count (M_A and 2p LOO)
  * consistency with h2/c combined.csv overlapping N
"""
import sys, os, math, json, csv
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUTD = os.path.join(ROOT, "u1", "out")

def load():
    rows = {}
    for line in open(os.path.join(OUTD, "sweep.jsonl")):
        r = json.loads(line); rows[int(r["N"])] = r
    return [rows[N] for N in sorted(rows)]

def is_2p(N):
    p = N // 2
    if N % 2 or p < 2: return False
    if p < 2: return False
    for d in range(2, int(p**0.5)+1):
        if p % d == 0: return False
    return True

def lgamma_ln(x):
    return math.lgamma(x)

def lognorm_sf(x, mu, sig):
    # P(Z > x) for log Z ~ N(mu,sig^2); x>0
    if x <= 0: return 1.0
    t = (math.log(x) - mu) / sig
    return 0.5*math.erfc(t/math.sqrt(2))

def main():
    rows = load()
    Ns = [r["N"] for r in rows]
    print("loaded %d rows, N in [%d,%d]" % (len(rows), Ns[0], Ns[-1]))
    evens_all = list(range(22028, 30001, 2))
    missing = [N for N in evens_all if N not in set(Ns)]
    print("coverage: %d / %d  missing=%d" % (len(rows), len(evens_all), len(missing)))
    c = np.array([r["c"] for r in rows]); Th = np.array([r["Theta"] for r in rows])
    rho = c / Th
    feas = np.array([r["feasible"] for r in rows], dtype=bool)
    print("cbar: mean %.4f median %.4f std %.4f min %.4f max %.4f" % (c.mean(), np.median(c), c.std(), c.min(), c.max()))
    print("Theta: min %.4f max %.4f" % (Th.min(), Th.max()))
    print("feasible (eta<=1/4): %d / %d" % (feas.sum(), len(feas)))
    fail = [(r["N"], r["c"], r["Theta"], r["rho"]) for r in rows if r["rho"] > 1.0]
    print("FAILURES rho>1: %d" % len(fail))
    for f in sorted(fail, key=lambda x: -x[3])[:40]:
        print("   N=%d c=%.5f Theta=%.5f rho=%.4f  %s" % (f[0], f[1], f[2], f[3], "2p" if is_2p(f[0]) else ""))
    top = sorted(rows, key=lambda r: -r["rho"])[:20]
    print("top-20 tightest:")
    for r in top:
        print("   N=%d rho=%.4f c=%.5f Theta=%.5f S=%.4f eta=%.4f %s" % (
            r["N"], r["rho"], r["c"], r["Theta"], r["SN"], r["eta"], "2p" if is_2p(r["N"]) else ("4|N" if r["N"]%4==0 else "")))
    # subsets
    sub2p = [r for r in rows if is_2p(r["N"])]
    sub4 = [r for r in rows if r["N"] % 4 == 0]
    sub2 = [r for r in rows if r["N"] % 4 == 2]
    for name, sub in [("2p", sub2p), ("4|N", sub4), ("N=2 mod4", sub2)]:
        cc = np.array([r["c"] for r in sub])
        rr = np.array([r["rho"] for r in sub])
        print("%-9s n=%4d mean c=%.4f median=%.4f std=%.4f  failures=%d  mean rho=%.3f" % (
            name, len(sub), cc.mean(), np.median(cc), cc.std(), int((rr>1).sum()), rr.mean()))
    # t3 model prediction: log c = a + b log S + N(0,sigma^2) (M_A, n=288) and 2p LOO lognormal
    aA, bA, sA = 0.2531, -0.2867, 0.1176
    mu2p, s2p = 0.1754, 0.1084
    predA = 0.0; pred2p = 0.0
    for r in rows:
        predA += lognorm_sf(r["Theta"], aA + bA*math.log(r["SN"]), sA)
        if is_2p(r["N"]):
            pred2p += lognorm_sf(r["Theta"], mu2p, s2p)
    print("t3-model predicted failures over all %d evens: M_A %.1f ; over 2p-subset %.1f (n2p=%d)" % (
        len(rows), predA, pred2p, len(sub2p)))
    # consistency with h2/c combined.csv
    comb = {}
    p = os.path.join(ROOT, "h2", "c", "data", "combined.csv")
    if os.path.exists(p):
        for row in csv.DictReader(open(p)):
            comb[int(float(row["N"]))] = float(row["c"])
    overlap = [(N, r["c"], comb[N]) for N in comb if 22028 <= N <= 30000 for r in rows if r["N"] == N]
    if overlap:
        d = [abs(c1-c2)/c2 for _, c1, c2 in overlap]
        print("h2/c overlap n=%d  max rel diff=%.2e  mean=%.2e" % (len(overlap), max(d), sum(d)/len(d)))
        for N, c1, c2 in sorted(overlap): print("   N=%d  ours=%.6f  csv=%.6f" % (N, c1, c2))
    # six-point baselines (for those inside our range: 22054 only)
    base = {2986:0.62103, 4006:0.55377, 10006:0.37165, 14002:0.33817, 22054:0.28433, 30030:0.34845}
    for N, bv in base.items():
        for r in rows:
            if r["N"] == N:
                print("baseline N=%d: ours=%.6f target=%.5f rel=%.2e" % (N, r["normT"], bv, abs(r["normT"]-bv)/bv))
    out = dict(
        n_rows=len(rows), n_evens=len(evens_all), missing=missing,
        c_mean=float(c.mean()), c_median=float(np.median(c)), c_std=float(c.std()),
        c_min=float(c.min()), c_max=float(c.max()),
        N_cmax=int(rows[int(np.argmax(c))]["N"]),
        Theta_min=float(Th.min()), Theta_max=float(Th.max()),
        n_failures=int(len(fail)),
        failures=sorted(fail, key=lambda x: -x[3]),
        top_tight=[dict(N=r["N"], rho=r["rho"], c=r["c"], Theta=r["Theta"], SN=r["SN"], eta=r["eta"]) for r in top],
        pred_fail_MA=predA, pred_fail_2p=pred2p,
        n_2p=len(sub2p), n_4div=len(sub4),
        subsets={name: dict(n=len(sub), mean=float(np.mean([r["c"] for r in sub])),
                            median=float(np.median([r["c"] for r in sub])),
                            std=float(np.std([r["c"] for r in sub])),
                            fails=int(sum(1 for r in sub if r["rho"]>1)))
                 for name, sub in [("2p", sub2p), ("4div", sub4), ("2mod4", sub2)]},
    )
    json.dump(out, open(os.path.join(OUTD, "analysis.json"), "w"), indent=2)
    print("wrote analysis.json")

if __name__ == "__main__":
    main()
