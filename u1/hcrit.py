"""u1/hcrit.py -- h_crit(N), admissible growth rate, slow-h tests."""
import sys, os, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"

def tmax(c):
    # Largest admissible t: Theta(t^2) >= c AND eta = t^2 <= 1/4.
    # The cap at 1/2 is the admissibility constraint; without it the uncapped
    # expression exceeds 1/2 on 1 < c < 2/sqrt(3).  Branch point 2/sqrt(3), not 1.
    return min(0.5, math.sqrt(0.5*(1.0 - math.sqrt(max(0.0, 1.0 - 1.0/(c*c))))))

def Theta_of_eta(eta):
    return 1.0/(2.0*math.sqrt(eta*(1.0-eta)))

def hcrit(c, N, SN):
    G = math.sqrt(N*SN)/math.log(N)**1.5
    return G*tmax(c), G

def load(fn):
    p = os.path.join(ROOT, "u1", "out", fn)
    if not os.path.exists(p): return []
    out = {}
    for line in open(p):
        try:
            r = json.loads(line); out[int(r["N"])] = r
        except Exception: pass
    return [out[N] for N in sorted(out)]

def analyze(rows, label, c_scale=1.0):
    print("\n== %s (n=%d, c_scale=%.4f) ==" % (label, len(rows), c_scale))
    hs = []; hlog = []; XL = []
    hlogloglog = []
    for r in rows:
        N = r["N"]; SN = r["SN"]; c = r["c"]*c_scale
        hc, G = hcrit(c, N, SN)
        hll = math.log(math.log(N))
        hlll = math.log(max(math.log(math.log(N)), 1e-9))
        hs.append(hc); hlog.append(hll); XL.append((N, hc, hll, c))
        # (S) under h = logloglog
        eta = hlll*hlll*math.log(N)**3/(N*SN)
        Th = Theta_of_eta(eta) if eta < 0.25 else float("inf")
        hlogloglog.append((N, eta, Th, c, c <= Th))
    hs = np.array(hs); hlog = np.array(hlog)
    i = int(np.argmin(hs))
    print("min h_crit = %.4f at N=%d (h_loglog=%.4f, ratio=%.4f, c=%.4f)" % (
        hs[i], XL[i][0], XL[i][2], XL[i][2]/hs[i], XL[i][3]))
    print("h_crit: mean %.4f  min %.4f  max %.4f ; h_loglog/h_crit: min %.4f median %.4f max %.4f" % (
        hs.mean(), hs.min(), hs.max(), (hlog/hs).min(), np.median(hlog/hs), (hlog/hs).max()))
    bad = [(N, hc, hll) for (N, hc, hll, c) in XL if hll > hc]
    print("points where h=loglogN FAILS (h_loglog > h_crit): %d/%d" % (len(bad), len(rows)))
    # h = logloglog test
    fails = [x for x in hlogloglog if not x[4]]
    print("h=logloglogN: fails %d/%d ; eta range [%.4f, %.4f], Theta range [%.3f, %.3f]" % (
        len(fails), len(hlogloglog), min(x[1] for x in hlogloglog), max(x[1] for x in hlogloglog),
        min(x[2] for x in hlogloglog), max(x[2] for x in hlogloglog)))
    if fails:
        print("  fails:", [(x[0], round(x[2],3), round(x[3],3)) for x in fails])
    # also test h = sqrt(loglogN)*c for a few constants
    for cc in (1.0, 2.2, 2.3, 2.5):
        # fixed h = cc (constant): fails if cc > h_crit (for h const, eta=cc^2/G^2)
        nf = sum(1 for hc in hs if cc > hc)
        nf2 = sum(1 for (N, hc, hll, c) in XL if cc*math.sqrt(hll) > hc)
        print("  h=%.2f const: fails %d/%d ; h=%.2f*sqrt(loglogN): fails %d/%d" % (cc, nf, len(rows), cc, nf2, len(rows)))
    return dict(min_hcrit=float(hs.min()), N_min_hcrit=int(XL[i][0]),
                n_loglog_fail=len(bad), n_logloglog_fail=len(fails),
                ratio_min=float((hlog/hs).min()), ratio_med=float(np.median(hlog/hs)))

if __name__ == "__main__":
    rows = load("scan_2p_full.jsonl")
    res = {}
    res["2p_T10"] = analyze(rows, "2p full config T=10")
    print("\nNOTE: c_scale>1 approximates T=20 correction (multiplicative);")
    print("      min h_crit scales linearly with c for c>1 approx (see tmax).")
