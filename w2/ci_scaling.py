
"""w2/ci_scaling.py -- empirical scaling of the 90% profile-CI half-width h90 of xi(q90) with sample size.

Motivation: w1 projected "n~1071 gives h90=0.17" from the asymptotic null sd 1.645*sd_null.  The observed
profile CI is much wider.  This script empirically measures h90(m) by subsampling the FINAL pooled w2
sample at sizes m (without replacement), so the "how many more points?" answer does not assume 1/sqrt(n).

Usage: W2_B=80 W2_SIZES=700,800,900,1000,1100 ./.venv/bin/python w2/ci_scaling.py
Output: w2/out/ci_scaling.json
"""
import os
for v in ["OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","NUMEXPR_NUM_THREADS"]:
    os.environ[v] = "1"
import sys, json, math
import numpy as np
from scipy import stats, optimize
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "w2", "out")

def gpd_nll(xi, beta, x):
    n_ = len(x)
    if not np.isfinite(beta) or beta <= 0: return 1e12
    if abs(xi) < 1e-12:
        return n_ * math.log(beta) + float(np.sum(x)) / beta
    z = 1.0 + xi * x / beta
    if np.any(z <= 0): return 1e12
    return n_ * math.log(beta) + (1.0 + 1.0 / xi) * float(np.sum(np.log(z)))

def gpd_fit(x):
    x = np.asarray(x, float)
    def nll(par):
        return gpd_nll(par[0], math.exp(par[1]), x)
    best = None
    for xi0 in (0.05, -0.15, 0.3):
        r = optimize.minimize(nll, [xi0, math.log(max(np.mean(x), 1e-8) * 0.9)], method="L-BFGS-B",
                              bounds=[(-0.95, 2.5), (math.log(1e-8), math.log(1e3))])
        if np.isfinite(r.fun) and (best is None or r.fun < best.fun): best = r
    if best is None: raise RuntimeError("GPD fit failed")
    return float(best.x[0]), float(math.exp(best.x[1])), float(best.fun)

def gpd_lr0(x):
    x = np.asarray(x, float); n_ = len(x); xbar = float(x.mean())
    xi, beta, nll = gpd_fit(x)
    return dict(xi=xi, beta=beta)

def gpd_profile_ci90(x, xis=None):
    x = np.asarray(x, float); n_ = len(x)
    if xis is None: xis = np.linspace(-0.9, 2.0, 147)
    lb_hi = math.log(max(50 * float(x.mean()), 1e-3))
    xmax = float(x.max()); prof = np.empty(len(xis))
    for i, xi in enumerate(xis):
        def negll(lb): return gpd_nll(xi, math.exp(lb), x)
        lo = math.log(1e-10)
        if xi < 0: lo = max(lo, math.log(max(-xi * xmax * 1.0000001, 1e-10)))
        if lo >= lb_hi: prof[i] = 1e12; continue
        r = optimize.minimize_scalar(negll, bounds=(lo, lb_hi), method="bounded", options=dict(xatol=1e-10))
        prof[i] = float(r.fun)
    k = int(np.argmin(prof)); nllmin = float(prof[k]); xihat = float(xis[k])
    try:
        xi_mle, _, nll_mle = gpd_fit(x)
        if nll_mle <= nllmin: xihat = xi_mle; nllmin = nll_mle
    except Exception: pass
    cr = float(stats.chi2.ppf(0.90, 1)); ok = prof <= nllmin + cr
    idx = np.where(ok)[0]
    if not len(idx): return xihat, [xihat, xihat], True, True
    i0, i1 = int(idx[0]), int(idx[-1])
    off = bool(i0 == 0); ohi = bool(i1 == len(xis) - 1)
    lo = float(xis[i0]); hi = float(xis[i1])
    if i0 > 0:
        d0, d1 = prof[i0] - (nllmin + cr), prof[i0 - 1] - (nllmin + cr)
        if d1 != d0: lo = float(xis[i0] - (xis[i0] - xis[i0 - 1]) * d0 / (d1 - d0))
    if i1 < len(xis) - 1:
        d0, d1 = prof[i1] - (nllmin + cr), prof[i1 + 1] - (nllmin + cr)
        if d1 != d0: hi = float(xis[i1] + (xis[i1 + 1] - xis[i1]) * d0 / (d1 - d0))
    return xihat, [lo, hi], off, ohi

def thr_exceed(yv, q):
    ys = np.sort(np.asarray(yv, float))[::-1]
    k = int(round((1.0 - q) * len(ys))); k = max(8, min(k, len(ys) - 5))
    return ys[:k] - ys[k]

D = json.load(open(os.path.join(OUT, "data_used_w2.json")))
y = np.array(D["y"], float); N = np.array(D["N"], float)
n = len(y)
B = int(os.environ.get("W2_B", "80"))
if "W2_SIZES" in os.environ:
    sizes = [int(s) for s in os.environ["W2_SIZES"].split(",") if s.strip()]
else:
    sizes = [int(round(f * n)) for f in (0.62, 0.72, 0.82, 0.91)] + [n]
sizes = sorted(set(s for s in sizes if 300 <= s <= n))
rng = np.random.default_rng(20261128)
print("n=%d  B=%d  sizes=%s" % (n, B, sizes), flush=True)
res = dict(n_final=int(n), B=int(B), sizes=sizes, points=[])
for m in sizes:
    hs, xis, ciw, nopen = [], [], [], 0
    for b in range(B):
        if m >= n:
            yv = y
        else:
            idx = rng.choice(n, m, replace=False)
            yv = y[idx]
        try:
            ex = thr_exceed(yv, 0.90); f = gpd_lr0(ex)
            xh, ci, ol, oh = gpd_profile_ci90(ex)
        except Exception:
            continue
        hs.append(max(xh - ci[0], ci[1] - xh)); xis.append(xh); ciw.append(ci[1] - ci[0])
        nopen += int(ol or oh)
    e = dict(m=int(m), n_u=int(round(0.1 * m)), B_eff=len(hs),
             h90_mean=float(np.mean(hs)), h90_med=float(np.median(hs)),
             h90_q10=float(np.quantile(hs, 0.10)), h90_q90=float(np.quantile(hs, 0.90)),
             width_mean=float(np.mean(ciw)), xi_mean=float(np.mean(xis)), xi_sd=float(np.std(xis)),
             n_open_bounds=int(nopen))
    res["points"].append(e)
    print("  m=%4d n_u=%3d  h90 mean=%.3f median=%.3f [%.3f,%.3f]  xi=%.3f sd=%.3f  open=%d"
          % (e["m"], e["n_u"], e["h90_mean"], e["h90_med"], e["h90_q10"], e["h90_q90"],
             e["xi_mean"], e["xi_sd"], e["n_open_bounds"]), flush=True)
# empirical power law h90(m) ~ A * m^-alpha (fit only subsample sizes m < n_final)
try:
    ms = np.array([e["m"] for e in res["points"] if e["m"] < n], float)
    hs = np.array([e["h90_mean"] for e in res["points"] if e["m"] < n], float)
    sel = (ms > 0) & (hs > 0)
    if sel.sum() >= 2:
        sl, ic, rv, pv, se = stats.linregress(np.log(ms[sel]), np.log(hs[sel]))
        alpha = -float(sl)
        A = float(math.exp(ic))
        n_need = float((A / 0.17) ** (1.0 / alpha)) if alpha > 0 else float("nan")
        res["fit"] = dict(alpha=alpha, A=A, alpha_se=float(se), r2=float(rv ** 2),
                          n_need_h90_0p17=n_need,
                          n_need_h90_0p05=float((A / 0.05) ** (1.0 / alpha)) if alpha > 0 else float("nan"))
        print("\nfit h90(m) = %.4f * m^-%.3f (R2=%.3f) -> n(0.17)~%.0f   n(0.05)~%.0f"
              % (A, alpha, rv ** 2, n_need, res["fit"]["n_need_h90_0p05"]), flush=True)
except Exception as ex:
    print("power-law fit failed:", repr(ex))
json.dump(res, open(os.path.join(OUT, "ci_scaling.json"), "w"), indent=1)
print("wrote w2/out/ci_scaling.json")
