"""s3/h_analysis.py -- The (S) threshold in *h-units* (h8 discipline).

Paper (2.28):  S(N;h)  <=>  ||T_N|| <= S(N)/(2 h(N) sqrt(1-eta_N)),
eta_N = h^2 (log N)^3 /(N S(N))  <= 1/4,  h(N)->inf.
With delta_N = sqrt(S/N) log(N)^{3/2} and cbar = ||T_N||/delta_N this is
  cbar <= 1/(2 sqrt(eta(1-eta))) =: Theta(eta(eta))  ;  Theta >= Theta(1/4) = 2/sqrt(3) = 1.1547.

So "the threshold" is NOT a fixed constant: it is a one-parameter family Theta(h).
  - The *universal* (h-independent) lower bound is 1.1547 (attained at eta=1/4).
  - For the particular choice h = loglog N one gets 1.1547 (capped at 2986), 1.1715, 2.5894.
  - For slower h it grows without bound; for faster h it decreases to 1.1547.
We compute, for each of the 288 measured N, the largest admissible h:
   h_max(N) = min( root of ||T_N|| = S/(2h sqrt(1-eta(h))) ,  h_eta = 0.5 sqrt(N S/(log N)^3) ).
(S) is numerically satisfied with h=loglog N iff h_max >= h_ll(N).

Output: s3/out/h_analysis.json
"""
import os, sys, math, json
import numpy as np

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "s3", "out"); os.makedirs(OUT, exist_ok=True)

rows = [l.strip().split(",") for l in open(os.path.join(ROOT, "h2/c/data/combined.csv"))][1:]
by = {}
for r in rows:
    N = int(float(r[0])); rec = dict(N=N, c=float(r[1]), S=float(r[2]), dt=float(r[3]))
    if N not in by or rec["dt"] < by[N]["dt"]:
        by[N] = rec
data = [by[k] for k in sorted(by)]

def hmax_eta(N, S):
    L = math.log(N)
    return 0.5 * math.sqrt(N * S / L ** 3)

def norm_rhs(N, S, h):
    L = math.log(N)
    eta = h * h * L * L * L / (N * S)
    if eta >= 1.0:
        return float("inf")
    return S / (2.0 * h * math.sqrt(max(1.0 - eta, 1e-12)))

def hmax_norm(N, S, Tn):
    """largest h with ||T|| <= S/(2h sqrt(1-eta(h))); bisection on log h."""
    lo, hi = 1e-6, hmax_eta(N, S)
    if norm_rhs(N, S, hi) >= Tn:      # (S) even holds at the eta=1/4 boundary
        return hi
    for _ in range(80):
        mid = math.sqrt(lo * hi)
        if norm_rhs(N, S, mid) >= Tn:
            lo = mid
        else:
            hi = mid
    return math.sqrt(lo * hi)

recs = []
for d in data:
    N, S, c = d["N"], d["S"], d["c"]
    L = math.log(N)
    delta = math.sqrt(S / N) * L ** 1.5
    Tn = c * delta
    hll = math.log(max(L, math.e))
    eta_ll = hll ** 2 * L ** 3 / (N * S)
    eta_ll_eff = min(eta_ll, 0.25)
    Theta_ll = 1.0 / (2.0 * math.sqrt(eta_ll_eff * (1 - eta_ll_eff)))
    hE = hmax_eta(N, S)
    hN = hmax_norm(N, S, Tn)
    hmax = min(hN, hE)
    recs.append(dict(N=N, S=S, c=c, delta=delta, Tn=Tn, L=L, h_ll=hll,
                     eta_ll=eta_ll, eta_ll_eff=eta_ll_eff, Theta_ll=Theta_ll,
                     h_eta=hE, h_norm=hN, h_max=hmax,
                     pass_ll=bool(hmax >= hll),
                     rho_ll=float(c / Theta_ll),
                     h_over_hll=float(hmax / hll)))

arr = {k: np.array([r[k] for r in recs], float) for k in
       ["N", "c", "h_ll", "h_max", "h_over_hll", "Theta_ll", "rho_ll", "eta_ll", "h_eta", "h_norm"]}
arr["pass_ll"] = np.array([1.0 if r["pass_ll"] else 0.0 for r in recs])
logN = np.log(arr["N"])
print("n =", len(recs))
print("h_max range: %.3f .. %.3f" % (arr["h_max"].min(), arr["h_max"].max()))
print("h_max/h_ll : min %.3f  median %.3f  max %.3f" % (arr["h_over_hll"].min(), np.median(arr["h_over_hll"]), arr["h_over_hll"].max()))
slope, ic = np.polyfit(logN, np.log(arr["h_max"]), 1)
print("h_max ~ N^%.3f   (expected ~ N^0.5 for cbar=O(1))" % slope)
for lo in [0, 3000, 10000, 20000, 25000, 30000, 50000, 100000]:
    m = arr["N"] >= lo
    if m.sum():
        print("  N>=%7.0f n=%3d  frac pass(h=loglog)=%.3f  worst rho_ll=%.3f  min h_max/h_ll=%.3f" %
              (lo, m.sum(), arr["pass_ll"][m].mean(), arr["rho_ll"][m].max(), arr["h_over_hll"][m].min()))
# explicit admissible slow h: h = (log N)^p ; find p such that ALL sampled N pass
print("\nExplicit admissible slow h = (log N)^p (check eta<=1/4 and c<=Theta):")
slow = {}
for A, p in [(1.0, 0.02), (1.0, 0.05), (0.9, 0.05), (0.8, 0.05), (0.75, 0.1), (0.8, 0.1),
              (0.85, 0.15), (0.9, 0.2), (1.0, 0.1), (1.0, 0.15)]:
    p_eff = p
    ok_all, worst = True, -1e9
    for r in recs:
        L = r["L"]; h = A * L ** p_eff
        eta = h * h * L ** 3 / (r["N"] * r["S"])
        if eta > 0.25:
            ok_all = False; worst = max(worst, -1.0); continue
        Theta = 1.0 / (2.0 * math.sqrt(eta * (1 - eta)))
        worst = max(worst, r["c"] / Theta)
        if r["c"] > Theta: ok_all = False
    tag = "A=%.2f p=%.2f" % (A, p_eff)
    slow[tag] = dict(all_pass=bool(ok_all), worst_c_over_Theta=float(worst),
                     h_at_2986=float(A * math.log(2986) ** p_eff),
                     h_at_1e6=float(A * math.log(1e6) ** p_eff))
    print("  %-12s: all pass=%-5s  worst c/Theta=%.3f  h(2986)=%.2f h(1e6)=%.2f" %
          (tag, ok_all, worst, A * math.log(2986) ** p_eff, A * math.log(1e6) ** p_eff))
# three reference N with the paper's h = loglog N
print("\nReference table at the six baseline N (h=loglog N):")
print("     N     logN   h_ll   eta_ll   Theta_ll   cbar    pass?  h_max  h_max/h_ll")
for r in recs:
    if r["N"] in (2986, 4006, 10006, 14002, 22054, 30030):
        print("  %6d  %5.2f  %5.2f  %7.4f  %8.4f  %6.4f  %-5s  %6.3f  %6.3f" %
              (r["N"], r["L"], r["h_ll"], r["eta_ll"], r["Theta_ll"], r["c"],
               r["pass_ll"], r["h_max"], r["h_over_hll"]))
# crossover N* where h_max = loglog N  (interpolate)
order = np.argsort(arr["N"])
Ns, rat = arr["N"][order], arr["h_over_hll"][order]
cross = None
for i in range(len(Ns) - 1):
    if rat[i] < 1 <= rat[i + 1]:
        cross = float(math.exp(np.interp(1.0, [rat[i], rat[i + 1]], [math.log(Ns[i]), math.log(Ns[i + 1])])))
        break
print("\ncrossover N* where h_max = loglog N : ~ %.0f" % (cross if cross else float("nan")))

out = dict(n=len(recs), h_max_slope_in_N=float(slope), slow_h=slow, crossover_N=cross,
           h_over_hll_quantiles=[float(x) for x in np.quantile(arr["h_over_hll"], [0.01, 0.05, 0.25, 0.5, 0.75, 0.95, 0.99])],
           frac_pass_ll=float(arr["pass_ll"].mean()),
           recs=recs)
with open(os.path.join(OUT, "h_analysis.json"), "w") as f:
    json.dump(out, f, indent=1)
print("saved s3/out/h_analysis.json")
