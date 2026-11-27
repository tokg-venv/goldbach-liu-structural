"""s3/goldbach_link.py -- Does the cbar fluctuation track the *actual* Goldbach error?

The paper's identity:  c_phi S(N) - G(N) = <T_N v_N, v_N>,  ||v_N||^2 ~phi 1.
The exact Goldbach count G(N) is cheaply computable for N<=1e6 by sieve.  If the
operator-norm fluctuation cbar(N) correlates (within narrow N windows, after
controlling S(N)) with the normalized Goldbach error, that is direct evidence that
both are driven by the same L-function / Lambda-Lambda fine structure.

Output: s3/out/goldbach.json
"""
import os, sys, math, json
import numpy as np
from scipy import stats

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "s3", "out"); os.makedirs(OUT, exist_ok=True)

# --- load deduped cbar table (same rule as analyze_stats.py)
rows = [l.strip().split(",") for l in open(os.path.join(ROOT, "h2/c/data/combined.csv"))][1:]
by = {}
for r in rows:
    N = int(float(r[0])); rec = dict(N=N, c=float(r[1]), S=float(r[2]), dt=float(r[3]))
    if N not in by or rec["dt"] < by[N]["dt"]:
        by[N] = rec
data = [by[k] for k in sorted(by)]
N = np.array([d["N"] for d in data], np.int64)
c = np.array([d["c"] for d in data]); S = np.array([d["S"] for d in data])
print("n =", len(N), "Nmax =", N.max())

# --- sieve primes to 1e6
LMAX = int(N.max()) + 10
sieve = np.ones(LMAX, bool); sieve[:2] = False
for p in range(2, int(LMAX ** 0.5) + 1):
    if sieve[p]:
        sieve[p * p::p] = False
primes = np.where(sieve)[0]
print("primes up to %d: %d" % (LMAX, len(primes)))

def goldbach_count(n):
    ps = primes[primes <= n // 2]
    q = n - ps
    return int(sieve[q].sum())

G = np.array([goldbach_count(int(n)) for n in N])
main = S * N / np.log(N) ** 2
e = G / main - 1.0            # normalized Goldbach error
print("Goldbach count range:", G.min(), G.max(), " ; normalized error: mean %.4f std %.4f" % (e.mean(), e.std(ddof=1)))

# --- window definition (factor-1.12 bins in logN, keep bins with >=8 points)
grp = np.floor(np.log(N) / 0.1133).astype(int)

def within_resid(y, x):
    """per-group residuals after removing x (linear); return pooled residuals"""
    ry = np.zeros_like(y); rx = np.zeros_like(x)
    for g in np.unique(grp):
        m = grp == g
        if m.sum() < 2: ry[m] = y[m] - y[m].mean(); rx[m] = x[m] - x[m].mean(); continue
        A = np.vstack([np.ones(m.sum()), x[m]]).T
        ry[m] = y[m] - A @ np.linalg.lstsq(A, y[m], rcond=None)[0]
        rx[m] = x[m] - A @ np.linalg.lstsq(A, x[m], rcond=None)[0]
    return ry, rx

logc = np.log(c); logS = np.log(S)
ry, rS = within_resid(logc, logS)
out = dict(n=int(len(N)), n_groups=int(len(np.unique(grp))),
           e_mean=float(e.mean()), e_std=float(e.std(ddof=1)),
           G_min=int(G.min()), G_max=int(G.max()))
print("\n--- correlations of cbar fluctuation with exact Goldbach error ---")
print("  (S-controlled within-window residuals; windows = logN/0.1133, %d groups)" % out["n_groups"])
for nm, v in [("e (signed Goldbach error)", e), ("|e|", np.abs(e)), ("log|e|", np.log(np.abs(e) + 1e-9)),
              ("e^2", e ** 2)]:
    rv, ry2 = within_resid(v, logS)
    # residualise v too for partial correlation
    r = float(np.corrcoef(rv, ry)[0, 1])
    # raw within-window (no S control)
    rr = []
    for g in np.unique(grp):
        m = grp == g
        if m.sum() >= 8:
            rr.append(stats.spearmanr(v[m], c[m]).statistic)
    out[nm] = dict(partial_r=float(r), mean_within_spearman=float(np.mean(rr)) if rr else None,
                   global_r=float(np.corrcoef(v, logc)[0, 1]))
    print("  %-28s partial r=%+.3f  global r=%+.3f  mean within-window Spearman=%+.3f"
          % (nm, r, out[nm]["global_r"], out[nm]["mean_within_spearman"] or 0))
# how big is the Goldbach error itself? compare its scatter with cbar scatter
print("\n  normalized Goldbach error |e|: median %.4f, 90%% %.4f, max %.4f"
      % (np.median(np.abs(e)), np.quantile(np.abs(e), .9), np.abs(e).max()))
# distribution / log-normal?
sw = stats.shapiro(np.log(c))
out["shapiro_logc"] = [float(sw.statistic), float(sw.pvalue)]
with open(os.path.join(OUT, "goldbach.json"), "w") as f:
    json.dump(out, f, indent=1, default=float)
print("saved s3/out/goldbach.json")
