"""w1/analyze_tail.py -- tail index of cbar = ||T_N||/delta_N on a homogeneous N=2p family.

Pre-registered analysis (see w1/prereg.md). Reads w1/out/scan_w1_s*.jsonl + u1/out/scan_2p_full.jsonl
(252 pre-existing points, same T=10/dt=0.1 config, 3 recomputed bit-identically).
Outputs w1/out/analysis.json and a text summary w1/out/analysis_summary.txt.
"""
import os
for v in ["OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"]:
    os.environ[v] = "1"
import sys, json, math, glob, time
import numpy as np
from scipy import stats, optimize

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "w1", "out")
C2 = 0.6601618158468696
S2P = 2 * C2
QS = [0.75, 0.80, 0.85, 0.875, 0.90, 0.925, 0.95, 0.975]
PRIMARY_QS = QS[:7]            # n_u >= 30 at n ~ 800
HILL_KS = list(range(10, 101, 5))
RES = {}
rng = np.random.default_rng(20261127)
T0 = time.time()

def log(*a):
    print(*a, flush=True)

# =============================================================== load data
def is_prime(n):
    n = int(n)
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def load_all():
    recs = {}
    p = os.path.join(ROOT, "u1", "out", "scan_2p_full.jsonl")
    for line in open(p):
        r = json.loads(line)
        recs[int(r["N"])] = dict(N=int(r["N"]), c=float(r["c"]), SN=float(r["SN"]),
                                T=float(r["T"]), dt=float(r["dt"]), src="u1",
                                secs=r.get("secs"), herm=r.get("herm"))
    n_new = 0
    for fn in sorted(glob.glob(os.path.join(OUT, "scan_w1_s*.jsonl"))):
        for line in open(fn):
            try: r = json.loads(line)
            except Exception: continue
            N = int(r["N"]); recs[N] = dict(N=N, c=float(r["c"]), SN=float(r["SN"]),
                                            T=float(r["T"]), dt=float(r["dt"]), src="w1",
                                            secs=r.get("secs"), herm=r.get("herm"),
                                            nch=r.get("nch"), phiN=r.get("phiN"))
            n_new += 1
    return recs, n_new

recs, n_new = load_all()
rows = []
for N in sorted(recs):
    r = recs[N]
    if not (r["T"] == 10.0 and abs(r["dt"] - 0.1) < 1e-12): continue
    if N % 4 != 2 or not is_prime(N // 2): continue          # N = 2p, p odd prime
    if not (20000 <= N <= 45000): continue
    if abs(r["SN"] - S2P) > 1e-3: continue                   # homogeneity of S
    rows.append(r)
Narr = np.array([r["N"] for r in rows], float)
carr = np.array([r["c"] for r in rows], float)
SNarr = np.array([r["SN"] for r in rows], float)
srca = np.array([r["src"] for r in rows])
y = np.log(carr)
n = len(y)
assert n > 50, "too few points"
log("data: n=%d  N in [%d,%d]  (u1=%d, w1-new=%d)  new records loaded=%d"
    % (n, Narr.min(), Narr.max(), int((srca == "u1").sum()), int((srca == "w1").sum()), n_new))
comp = dict(n=int(n), Nmin=int(Narr.min()), Nmax=int(Narr.max()),
            n_u1=int((srca == "u1").sum()), n_w1=int((srca == "w1").sum()),
            n_low=int((Narr < 22028).sum()), n_core=int(((Narr >= 22028) & (Narr <= 36000)).sum()),
            n_ext=int((Narr > 36000).sum()))
RES["composition"] = comp
log("composition:", comp)

mu = float(y.mean()); sd = float(y.std(ddof=1))
log("y=log cbar: mean=%.5f  sd=%.5f  median=%.5f  skew=%.4f  exkurt=%.4f"
    % (mu, sd, np.median(y), stats.skew(y), stats.kurtosis(y)))
RES["y_stats"] = dict(n=n, mean=mu, sd=sd, median=float(np.median(y)),
                      skew=float(stats.skew(y)), exkurt=float(stats.kurtosis(y)),
                      c_mean=float(carr.mean()), c_median=float(np.median(carr)),
                      c_min=float(carr.min()), c_max=float(carr.max()),
                      SN_min=float(SNarr.min()), SN_max=float(SNarr.max()))

# 30-point homogeneity/pipeline sample (task requirement: first 30 points of the new enumeration)
sub30 = [dict(N=int(r["N"]), c=float(r["c"]), SN=float(r["SN"]), nch=r.get("nch"),
              herm=r.get("herm"), secs=r.get("secs"), src=r["src"]) for r in rows[:30]]
RES["sample30"] = sub30
log("\n=== 30-point homogeneity sample ===")
for r in sub30[:6]:
    log("  N=%d nch=%s SN=%.10f herm=%s c=%.5f secs=%s" % (r["N"], r["nch"], r["SN"], r["herm"], r["c"], r["secs"]))
log("  ... (all 30 in analysis.json: N in [%d,%d], SN rel range %.2e, herm max %.2e)"
    % (sub30[0]["N"], sub30[-1]["N"], (max(r["SN"] for r in sub30) - min(r["SN"] for r in sub30)) / S2P,
       max(abs(r["herm"]) for r in sub30 if r["herm"] is not None)))

# =============================================================== homogeneity checks
log("\n=== homogeneity of the 2p family ===")
sl, ic, rv, pv, se = stats.linregress(np.log(Narr), y)
sp_rho, sp_p = stats.spearmanr(Narr, y)
terc = np.array_split(np.argsort(Narr), 3)
terc_stats = []
for i, idx in enumerate(terc):
    terc_stats.append(dict(block=i + 1, n=int(len(idx)), Nmin=int(Narr[idx].min()), Nmax=int(Narr[idx].max()),
                           mean=float(y[idx].mean()), sd=float(y[idx].std(ddof=1))))
ks12 = stats.ks_2samp(y[terc[0]], y[terc[1]])
ks13 = stats.ks_2samp(y[terc[0]], y[terc[2]])
ks23 = stats.ks_2samp(y[terc[1]], y[terc[2]])
res_hom = dict(slope_vs_logN=float(sl), slope_se=float(se), slope_p=float(pv),
               spearman_rho=float(sp_rho), spearman_p=float(sp_p),
               SN_rel_range=float((SNarr.max() - SNarr.min()) / S2P),
               terciles=terc_stats,
               ks_pairs={"1v2": float(ks12.pvalue), "1v3": float(ks13.pvalue), "2v3": float(ks23.pvalue)},
               herm_max=float(max(abs(r["herm"]) for r in rows if r.get("herm") is not None)))
RES["homogeneity"] = res_hom
log("  S rel range %.2e ; herm max %.2e" % (res_hom["SN_rel_range"], res_hom["herm_max"]))
log("  y vs logN: slope=%+.5f +- %.5f (p=%.3f) ; Spearman rho=%+.3f (p=%.3f)"
    % (sl, se, pv, sp_rho, sp_p))
for t in terc_stats:
    log("  tercile %d: N=[%d,%d] n=%d mean=%.4f sd=%.4f" % (t["block"], t["Nmin"], t["Nmax"], t["n"], t["mean"], t["sd"]))
log("  KS p (1v2,1v3,2v3) = %.3f %.3f %.3f" % (ks12.pvalue, ks13.pvalue, ks23.pvalue))

# =============================================================== GPD utilities (u2-validated forms)
def gpd_nll(xi, beta, x):
    n_ = len(x)
    if not np.isfinite(beta) or beta <= 0: return 1e12
    if abs(xi) < 1e-12:
        return n_ * math.log(beta) + float(np.sum(x)) / beta
    z = 1.0 + xi * np.asarray(x) / beta
    if np.any(z <= 0): return 1e12
    return n_ * math.log(beta) + (1.0 + 1.0 / xi) * float(np.sum(np.log(z)))

def gpd_fit(x):
    x = np.asarray(x, float); n_ = len(x); xbar = float(x.mean())
    if n_ < 5 or xbar <= 0: raise RuntimeError("bad exceedances")
    def negll(p): return gpd_nll(p[0], math.exp(p[1]), x)
    def grad(p):
        xi = p[0]; beta = math.exp(p[1])
        z = 1.0 + xi * x / beta
        if np.any(z <= 0) or abs(xi) < 1e-12: return np.array([0.0, 0.0])
        lnz = float(np.sum(np.log(z)))
        gbeta = -n_ / beta + (1.0 + 1.0 / xi) * float(np.sum(xi * x / beta ** 2 / z))
        gxi = lnz / xi ** 2 - (1.0 + 1.0 / xi) * float(np.sum(x / beta / z))
        return -np.array([gxi, gbeta * beta])
    best = None
    for x0 in [(0.1, math.log(xbar)), (-0.2, math.log(xbar))]:
        try:
            r = optimize.minimize(negll, x0, jac=grad, method="L-BFGS-B",
                                  bounds=[(-0.95, 2.0), (math.log(1e-10), math.log(1e3 * max(xbar, 1e-8)))])
        except Exception:
            continue
        if np.isfinite(r.fun) and (best is None or r.fun < best.fun): best = r
    if best is None: raise RuntimeError("GPD fit failed")
    return float(best.x[0]), float(math.exp(best.x[1])), float(best.fun)

def gpd_lr0(x):
    x = np.asarray(x, float); n_ = len(x); xbar = float(x.mean())
    xi, beta, nll = gpd_fit(x)
    nll0 = n_ * math.log(xbar) + n_
    return dict(n_u=int(n_), xi=xi, beta=beta, nll=nll, LR=float(max(0.0, 2.0 * (nll0 - nll))))

def gpd_profile(x, xis=None, levels=(0.90, 0.95)):
    """Profile likelihood CI for xi. Returns dict with xi_hat and CI bounds per level.
    Grid wide enough that bounds are interior (checked)."""
    x = np.asarray(x, float); n_ = len(x); xbar = float(x.mean())
    if xis is None:
        xis = np.linspace(-0.9, 2.0, 147)
    lb_hi = math.log(max(50 * xbar, 1e-3))
    prof = np.empty(len(xis))
    xmax = float(x.max())
    for i, xi in enumerate(xis):
        def negll(lb): return gpd_nll(xi, math.exp(lb), x)
        lo = math.log(1e-10)
        if xi < 0: lo = max(lo, math.log(max(-xi * xmax * 1.0000001, 1e-10)))
        if lo >= lb_hi:
            prof[i] = 1e12; continue
        r = optimize.minimize_scalar(negll, bounds=(lo, lb_hi), method="bounded", options=dict(xatol=1e-10))
        prof[i] = float(r.fun)
    k = int(np.argmin(prof)); nllmin = float(prof[k]); xihat = float(xis[k])
    # refine xihat with full MLE
    try:
        xi_mle, beta_mle, nll_mle = gpd_fit(x)
        if nll_mle <= nllmin:
            xihat = xi_mle; nllmin = nll_mle
    except Exception:
        pass
    out = dict(xi_hat=xihat, nll_min=nllmin, xis=[float(v) for v in xis], prof=[float(v) for v in prof])
    for lev in levels:
        crit = float(stats.chi2.ppf(lev, 1))
        ok = prof <= nllmin + crit
        if ok.any():
            idx = np.where(ok)[0]
            i0, i1 = int(idx[0]), int(idx[-1])
            lo = float(xis[i0]); hi = float(xis[i1])
            # linear interpolation for a smoother bound
            if i0 > 0:
                d0, d1 = prof[i0] - (nllmin + crit), prof[i0 - 1] - (nllmin + crit)
                if d1 != d0: lo = float(xis[i0] - (xis[i0] - xis[i0 - 1]) * d0 / (d1 - d0))
            if i1 < len(xis) - 1:
                d0, d1 = prof[i1] - (nllmin + crit), prof[i1 + 1] - (nllmin + crit)
                if d1 != d0: hi = float(xis[i1] + (xis[i1 + 1] - xis[i1]) * d0 / (d1 - d0))
            out["ci%.0f" % (100 * lev)] = [lo, hi]
            out["open_lo"] = bool(i0 == 0); out["open_hi"] = bool(i1 == len(xis) - 1)
        else:
            out["ci%.0f" % (100 * lev)] = [xihat, xihat]
    # one-sided 95% upper bound (Delta 2*l = 2.706)
    crit1 = float(stats.chi2.ppf(0.90, 1))
    ok = prof <= nllmin + crit1
    if ok.any():
        idx = np.where(ok)[0]
        out["ucb95"] = float(xis[int(idx[-1])])
    else:
        out["ucb95"] = xihat
    return out

def hill(yv, k):
    ys = np.sort(np.asarray(yv, float))[::-1]
    if k + 1 > len(ys): return np.nan
    u = ys[k]
    if u <= 0 or ys[0] <= 0: return np.nan
    return float(np.mean(np.log(ys[:k])) - math.log(u))

def thr_exceed(yv, q):
    ys = np.sort(np.asarray(yv, float))[::-1]
    k = int(round((1.0 - q) * len(ys)))
    k = max(8, min(k, len(ys) - 5))
    u = ys[k]
    return ys[:k] - u

def thr_stats(yv, q):
    ex = thr_exceed(yv, q)
    fit = gpd_lr0(ex)
    prof = gpd_profile(ex)
    prof1 = gpd_profile(ex, levels=(0.95,))
    out = dict(q=q, n_u=int(len(ex)), xi=fit["xi"], beta=fit["beta"], LR=fit["LR"],
               ci95=prof.get("ci95"), ci90=prof.get("ci90"), ucb95=prof.get("ucb95"))
    # drop-largest robustness
    if len(ex) > 10:
        ex2 = ex[1:]
        try:
            f2 = gpd_lr0(ex2)
            out["xi_dropmax"] = f2["xi"]; out["LR_dropmax"] = f2["LR"]
        except Exception:
            out["xi_dropmax"] = float("nan"); out["LR_dropmax"] = float("nan")
    else:
        out["xi_dropmax"] = float("nan"); out["LR_dropmax"] = float("nan")
    return out

# =============================================================== Hill plot
log("\n=== Hill plot (y = log cbar) ===")
ys_desc = np.sort(y)[::-1]
kmax_h = min(int(0.45 * n), len(ys_desc) - 2)
hill_ks_all = np.arange(5, kmax_h + 1)
hill_vals = np.array([hill(y, int(k)) for k in hill_ks_all])
RES["hill"] = dict(ks=[int(k) for k in hill_ks_all], xi=[float(v) for v in hill_vals])
line = []
for k in (10, 15, 20, 30, 40, 50, 75, 100):
    line.append("k=%d:%.3f" % (k, hill(y, k)))
log("  " + "  ".join(line))

# =============================================================== GPD threshold scan (observed)
log("\n=== GPD threshold scan (observed) ===")
obs_tab = []
for q in QS:
    t = thr_stats(y, q)
    obs_tab.append(t)
    log("  q=%.3f n_u=%3d xi=%+.3f beta=%.3f CI95=[%+.2f,%+.2f] CI90=[%+.2f,%+.2f] ucb95=%+.2f LR=%.2f xi(dropmax)=%+.3f"
        % (q, t["n_u"], t["xi"], t["beta"], t["ci95"][0], t["ci95"][1],
           t["ci90"][0], t["ci90"][1], t["ucb95"], t["LR"], t["xi_dropmax"]))
RES["gpd_observed"] = obs_tab

# =============================================================== H0 simulation (parametric bootstrap)
B = int(os.environ.get("W1_B", "1000"))
BSP = int(os.environ.get("W1_BSP", "800"))
XP = int(os.environ.get("W1_XP", "300"))
log("\n=== H0 simulation (lognormal), B=%d ===" % B)
t_sim = time.time()
sim_xi = np.full((B, len(QS)), np.nan)
sim_LR = np.full((B, len(QS)), np.nan)
sim_hill = np.full((B, len(HILL_KS)), np.nan)
for b in range(B):
    yb = rng.normal(mu, sd, n)
    for j, q in enumerate(QS):
        try:
            ex = thr_exceed(yb, q)
            f = gpd_lr0(ex)
            sim_xi[b, j] = f["xi"]; sim_LR[b, j] = f["LR"]
        except Exception:
            pass
    for j, k in enumerate(HILL_KS):
        sim_hill[b, j] = hill(yb, k)
    if (b + 1) % 250 == 0:
        log("  sim %d/%d  %.0fs" % (b + 1, B, time.time() - t_sim))
RES["h0_simulation"] = dict(B=B, n=n, mu=mu, sd=sd, sims_secs=float(time.time() - t_sim))

def qnan(a, qq):
    return float(np.nanquantile(a, qq))

h0 = dict(xi_mean=[float(np.nanmean(sim_xi[:, j])) for j in range(len(QS))],
          xi_sd=[float(np.nanstd(sim_xi[:, j])) for j in range(len(QS))],
          xi_q05=[qnan(sim_xi[:, j], 0.05) for j in range(len(QS))],
          xi_q50=[qnan(sim_xi[:, j], 0.50) for j in range(len(QS))],
          xi_q95=[qnan(sim_xi[:, j], 0.95) for j in range(len(QS))],
          LR_mean=[float(np.nanmean(sim_LR[:, j])) for j in range(len(QS))],
          LR_q95=[qnan(sim_LR[:, j], 0.95) for j in range(len(QS))],
          LR_q99=[qnan(sim_LR[:, j], 0.99) for j in range(len(QS))],
          hill_mean=[float(np.nanmean(sim_hill[:, j])) for j in range(len(HILL_KS))],
          hill_sd=[float(np.nanstd(sim_hill[:, j])) for j in range(len(HILL_KS))],
          hill_q95=[qnan(sim_hill[:, j], 0.95) for j in range(len(HILL_KS))])
RES["h0_null"] = h0
log("  null xi(q90)=%.3f +- %.3f  q95=%+.3f ; null LR(q90) q95=%.2f"
    % (h0["xi_mean"][4], h0["xi_sd"][4], h0["xi_q95"][4], h0["LR_q95"][4]))

# calibrated per-threshold p-values (one-sided, higher = heavier)
cal = []
for j, q in enumerate(QS):
    t = obs_tab[j]
    col = sim_xi[:, j][np.isfinite(sim_xi[:, j])]
    colL = sim_LR[:, j][np.isfinite(sim_LR[:, j])]
    p_xi = (1.0 + float(np.sum(col >= t["xi"]))) / (len(col) + 1.0)
    p_LR = (1.0 + float(np.sum(colL >= t["LR"]))) / (len(colL) + 1.0)
    p_xi_local = float(np.mean(col >= t["xi"])) if len(col) else float("nan")
    ent = dict(q=q, n_u=t["n_u"], xi=t["xi"], LR=t["LR"], p_xi_cal=p_xi, p_LR_cal=p_LR,
               null_xi_q95=h0["xi_q95"][j], null_LR_q95=h0["LR_q95"][j],
               ci95=t["ci95"], ci90=t["ci90"], ucb95=t["ucb95"],
               xi_dropmax=t["xi_dropmax"], LR_dropmax=t["LR_dropmax"])
    if j == 4:
        for kh in (20, 30, 40, 50, 75, 100):
            jj = HILL_KS.index(kh)
            hcol = sim_hill[:, jj][np.isfinite(sim_hill[:, jj])]
            hobs = hill(y, kh)
            ent["hill_k%d" % kh] = dict(k=kh, xi_H=hobs, p_cal=(1.0 + float(np.sum(hcol >= hobs))) / (len(hcol) + 1.0),
                                        null_q95=h0["hill_q95"][jj])
    cal.append(ent)
RES["calibrated"] = cal
log("\n=== calibrated per-threshold p-values ===")
for e in cal:
    log("  q=%.3f n_u=%3d xi=%+.3f p_xi=%.3f | LR=%.2f p_LR=%.3f"
        % (e["q"], e["n_u"], e["xi"], e["p_xi_cal"], e["LR"], e["p_LR_cal"]))
log("  Hill at k=50: xi_H=%.3f p=%.3f" % (cal[4]["hill_k50"]["xi_H"], cal[4]["hill_k50"]["p_cal"]))

# =============================================================== global max-z tests
def global_maxz(obs_vec, sim_mat, idxs):
    means = np.array([np.nanmean(sim_mat[:, j]) for j in idxs])
    sds = np.array([np.nanstd(sim_mat[:, j]) for j in idxs])
    sds[sds <= 0] = 1.0
    zobs = float(np.nanmax((np.asarray(obs_vec)[idxs] - means) / sds))
    zsim = np.nanmax((sim_mat[:, idxs] - means) / sds, axis=1)
    zsim = zsim[np.isfinite(zsim)]
    p = (1.0 + float(np.sum(zsim >= zobs))) / (len(zsim) + 1.0)
    return dict(z_obs=zobs, p=p, crit95=float(np.quantile(zsim, 0.95)), crit99=float(np.quantile(zsim, 0.99)))

gi = [j for j, q in enumerate(QS) if q in PRIMARY_QS]
G_xi = global_maxz([obs_tab[j]["xi"] for j in range(len(QS))], sim_xi, gi)
G_LR = global_maxz([obs_tab[j]["LR"] for j in range(len(QS))], sim_LR, gi)
G_hill = global_maxz([hill(y, k) for k in HILL_KS], sim_hill, list(range(len(HILL_KS))))
RES["global_tests"] = dict(G_xi=G_xi, G_LR=G_LR, G_hill=G_hill,
                           bonferroni_alpha=0.05 / 3.0,
                           p_min=float(min(G_xi["p"], G_LR["p"], G_hill["p"])),
                           p_bonf=float(min(1.0, 3.0 * min(G_xi["p"], G_LR["p"], G_hill["p"]))))
log("\n=== global max-z tests (pre-registered primary) ===")
log("  G_xi : z=%.2f p=%.3f (null q95=%.2f)" % (G_xi["z_obs"], G_xi["p"], G_xi["crit95"]))
log("  G_LR : z=%.2f p=%.3f (null q95=%.2f)" % (G_LR["z_obs"], G_LR["p"], G_LR["crit95"]))
log("  G_hill: z=%.2f p=%.3f (null q95=%.2f)" % (G_hill["z_obs"], G_hill["p"], G_hill["crit95"]))
log("  Bonferroni (3 tests): p_min=%.3f -> p_bonf=%.3f  (alpha=0.0167)"
    % (RES["global_tests"]["p_min"], RES["global_tests"]["p_bonf"]))

# =============================================================== semiparametric null H0'
# Pre-registered addendum (written before the final-data analysis): H0' = empirical body below u90
# (smoothed resampling) + exponential tail above u90, i.e. xi = 0 in the tail by construction.
# Rationale: the observed y already departs mildly from normality (skew/kurtosis); a normal-body null
# can turn body misfit into a false tail signal. H0' keeps the body nonparametric, so a GPD xi test
# under H0' is a direct test of "tail heavier than exponential" (xi=0).
log("\n=== semiparametric null H0' (empirical body + exponential tail above q90) ===")
ys_desc_ = np.sort(y)[::-1]
k90 = int(round(0.10 * n))
u90_obs = float(ys_desc_[k90])
body_pool = y[y <= u90_obs]
n_tail = k90
beta_exp = float(np.mean(ys_desc_[:k90] - u90_obs))
h_jit = 0.15 * float(np.std(body_pool)) / (len(body_pool) ** 0.2)
log("  u90=%.4f n_tail=%d beta_exp=%.4f body_n=%d jitter=%.4f" % (u90_obs, n_tail, beta_exp, len(body_pool), h_jit))
sim_xi_sp = np.full((BSP, len(QS)), np.nan); sim_LR_sp = np.full((BSP, len(QS)), np.nan)
sim_hill_sp = np.full((BSP, len(HILL_KS)), np.nan)
t_sp = time.time()
for b in range(BSP):
    nb = n - n_tail
    yb = np.concatenate([rng.choice(body_pool, nb, replace=True) + rng.normal(0, h_jit, nb),
                         u90_obs + rng.exponential(beta_exp, n_tail)])
    for j, q in enumerate(QS):
        try:
            ex = thr_exceed(yb, q); f = gpd_lr0(ex)
            sim_xi_sp[b, j] = f["xi"]; sim_LR_sp[b, j] = f["LR"]
        except Exception:
            pass
    for j, k in enumerate(HILL_KS):
        sim_hill_sp[b, j] = hill(yb, k)
    if (b + 1) % 250 == 0: log("  sp sim %d/%d %.0fs" % (b + 1, BSP, time.time() - t_sp))
h0sp = dict(xi_mean=[float(np.nanmean(sim_xi_sp[:, j])) for j in range(len(QS))],
            xi_sd=[float(np.nanstd(sim_xi_sp[:, j])) for j in range(len(QS))],
            xi_q95=[qnan(sim_xi_sp[:, j], 0.95) for j in range(len(QS))],
            LR_q95=[qnan(sim_LR_sp[:, j], 0.95) for j in range(len(QS))],
            hill_q95=[qnan(sim_hill_sp[:, j], 0.95) for j in range(len(HILL_KS))])
RES["h0sp"] = dict(BSP=BSP, u90=u90_obs, beta_exp=beta_exp, n_tail=n_tail, **h0sp)
log("  H0' null xi(q90)=%.3f +- %.3f q95=%+.3f ; LR(q90) q95=%.2f"
    % (h0sp["xi_mean"][4], h0sp["xi_sd"][4], h0sp["xi_q95"][4], h0sp["LR_q95"][4]))
cal_sp = []
for j, q in enumerate(QS):
    t = obs_tab[j]
    col = sim_xi_sp[:, j][np.isfinite(sim_xi_sp[:, j])]
    colL = sim_LR_sp[:, j][np.isfinite(sim_LR_sp[:, j])]
    cal_sp.append(dict(q=q, n_u=t["n_u"], xi=t["xi"], LR=t["LR"],
                       p_xi_cal=(1.0 + float(np.sum(col >= t["xi"]))) / (len(col) + 1.0),
                       p_LR_cal=(1.0 + float(np.sum(colL >= t["LR"]))) / (len(colL) + 1.0)))
RES["calibrated_sp"] = cal_sp
log("=== calibrated p-values under H0' (exponential tail) ===")
for e in cal_sp:
    log("  q=%.3f n_u=%3d xi=%+.3f p_xi=%.3f | LR=%.2f p_LR=%.3f"
        % (e["q"], e["n_u"], e["xi"], e["p_xi_cal"], e["LR"], e["p_LR_cal"]))
G_xi_sp = global_maxz([obs_tab[j]["xi"] for j in range(len(QS))], sim_xi_sp, gi)
G_LR_sp = global_maxz([obs_tab[j]["LR"] for j in range(len(QS))], sim_LR_sp, gi)
G_hill_sp = global_maxz([hill(y, k) for k in HILL_KS], sim_hill_sp, list(range(len(HILL_KS))))
RES["global_sp"] = dict(G_xi=G_xi_sp, G_LR=G_LR_sp, G_hill=G_hill_sp,
                        p_min=float(min(G_xi_sp["p"], G_LR_sp["p"], G_hill_sp["p"])),
                        p_bonf=float(min(1.0, 3.0 * min(G_xi_sp["p"], G_LR_sp["p"], G_hill_sp["p"]))))
log("=== global max-z tests under H0' ===")
log("  G_xi: z=%.2f p=%.3f | G_LR: z=%.2f p=%.3f | G_hill: z=%.2f p=%.3f | p_bonf=%.3f"
    % (G_xi_sp["z_obs"], G_xi_sp["p"], G_LR_sp["z_obs"], G_LR_sp["p"],
       G_hill_sp["z_obs"], G_hill_sp["p"], RES["global_sp"]["p_bonf"]))

def crit_from_null(sim_mat, idxs, level):
    means = np.array([np.nanmean(sim_mat[:, j]) for j in idxs])
    sds = np.array([np.nanstd(sim_mat[:, j]) for j in idxs]); sds[sds <= 0] = 1.0
    zsim = np.nanmax((sim_mat[:, idxs] - means) / sds, axis=1)
    return float(np.nanquantile(zsim, level)), means, sds

# =============================================================== power analysis
log("\n=== power (H1 = spliced GPD at q90, xi_alt) ===")
U90 = float(stats.norm.ppf(0.9)); PHI90 = float(stats.norm.pdf(U90))
BETA_STD = 0.10 / PHI90
log("  spliced alt in standardized units: u=%.4f beta=%.4f" % (U90, BETA_STD))

def gen_spliced_std(n_, xi):
    nb = rng.binomial(n_, 0.10)
    z = np.empty(n_)
    nt = n_ - nb
    z[:nt] = stats.norm.ppf(rng.random(nt) * 0.9)          # N(0,1) truncated at q90
    u = rng.random(nb)
    z[nt:] = U90 + (BETA_STD / xi) * ((1.0 - u) ** (-xi) - 1.0)
    return z

def stats_one(yv):
    xs = np.full(len(QS), np.nan); Ls = np.full(len(QS), np.nan)
    for j, q in enumerate(QS):
        try:
            ex = thr_exceed(yv, q); f = gpd_lr0(ex)
            xs[j] = f["xi"]; Ls[j] = f["LR"]
        except Exception:
            pass
    hs = np.array([hill(yv, k) for k in HILL_KS])
    return xs, Ls, hs

# null critical values from the H0 / H0' sims (same z-based statistics)
c_xi_95, m_xi, s_xi = crit_from_null(sim_xi, gi, 0.95)
c_LR_95, m_LR, s_LR = crit_from_null(sim_LR, gi, 0.95)
c_hill_95, m_hill, s_hill = crit_from_null(sim_hill, list(range(len(HILL_KS))), 0.95)
c_xi_sp95, m_xi_sp, s_xi_sp = crit_from_null(sim_xi_sp, gi, 0.95)
c_LR_sp95, m_LR_sp, s_LR_sp = crit_from_null(sim_LR_sp, gi, 0.95)
c_hill_sp95, m_hill_sp, s_hill_sp = crit_from_null(sim_hill_sp, list(range(len(HILL_KS))), 0.95)
# per-threshold q90 critical values
crit_xi_q90 = h0["xi_q95"][4]; crit_LR_q90 = h0["LR_q95"][4]
power = {}
for xi_alt in (0.05, 0.10, 0.15, 0.17, 0.25):
    stat_glob_xi = []; stat_glob_LR = []; stat_glob_hill = []
    stat_glob_xi_sp = []; stat_glob_hill_sp = []
    per_q = []
    for b in range(XP):
        z = gen_spliced_std(n, xi_alt)
        yb = mu + sd * z
        xs, Ls, hs = stats_one(yb)
        stat_glob_xi.append(np.nanmax((xs[gi] - m_xi) / s_xi))
        stat_glob_LR.append(np.nanmax((Ls[gi] - m_LR) / s_LR))
        stat_glob_hill.append(np.nanmax((hs - m_hill) / s_hill))
        stat_glob_xi_sp.append(np.nanmax((xs[gi] - m_xi_sp) / s_xi_sp))
        stat_glob_hill_sp.append(np.nanmax((hs - m_hill_sp) / s_hill_sp))
        per_q.append((xs[4], Ls[4]))
    stat_glob_xi = np.array(stat_glob_xi); stat_glob_LR = np.array(stat_glob_LR); stat_glob_hill = np.array(stat_glob_hill)
    stat_glob_xi_sp = np.array(stat_glob_xi_sp); stat_glob_hill_sp = np.array(stat_glob_hill_sp)
    pq = np.array(per_q)
    pw = dict(xi_alt=xi_alt,
              power_Gxi=float(np.mean(stat_glob_xi > c_xi_95)),
              power_GLR=float(np.mean(stat_glob_LR > c_LR_95)),
              power_Ghill=float(np.mean(stat_glob_hill > c_hill_95)),
              power_q90_xi=float(np.mean(pq[:, 0] > crit_xi_q90)),
              power_q90_LR=float(np.mean(pq[:, 1] > crit_LR_q90)),
              power_Gxi_sp=float(np.mean(stat_glob_xi_sp > c_xi_sp95)),
              power_Ghill_sp=float(np.mean(stat_glob_hill_sp > c_hill_sp95)),
              mean_xi_q90=float(np.nanmean(pq[:, 0])))
    power["%.2f" % xi_alt] = pw
    log("  xi_alt=%.2f: [LN null] G_xi=%.2f G_LR=%.2f G_hill=%.2f q90xi=%.2f | [SP null] G_xi=%.2f G_hill=%.2f | E[xi_hat q90]=%+.3f"
        % (xi_alt, pw["power_Gxi"], pw["power_GLR"], pw["power_Ghill"], pw["power_q90_xi"],
           pw["power_Gxi_sp"], pw["power_Ghill_sp"], pw["mean_xi_q90"]))
RES["power"] = dict(XP=XP, beta_std=BETA_STD, u_std=U90, results=power,
                    crit=dict(G_xi=c_xi_95, G_LR=c_LR_95, G_hill=c_hill_95,
                              xi_q90=crit_xi_q90, LR_q90=crit_LR_q90,
                              G_xi_sp=c_xi_sp95, G_hill_sp=c_hill_sp95))

# MDE at 80% for the best global test
def mde(pkey, target=0.80):
    xs = np.array([float(k) for k in power]); pw = np.array([power[k][pkey] for k in power])
    order = np.argsort(xs); xs, pw = xs[order], pw[order]
    if pw.max() < target: return None
    i = int(np.argmax(pw >= target))
    if i == 0: return float(xs[0])
    return float(xs[i - 1] + (target - pw[i - 1]) * (xs[i] - xs[i - 1]) / (pw[i] - pw[i - 1]))
RES["power"]["MDE80"] = {k: mde(k) for k in ("power_Gxi", "power_GLR", "power_Ghill", "power_q90_xi",
                                                  "power_Gxi_sp", "power_Ghill_sp")}
log("  MDE(80%% power): %s" % RES["power"]["MDE80"])

# =============================================================== model comparison
log("\n=== model comparison: lognormal vs heavy-tail alternatives ===")
def norm_logpdf(yv):
    m, s = float(np.mean(yv)), float(np.std(yv))
    return m, s, stats.norm.logpdf(yv, m, s)

def fit_t(yv):
    def nll(par):
        nu_, mu_, sg_ = par
        if nu_ <= 0.2 or sg_ <= 0: return 1e10
        return -float(np.sum(stats.t.logpdf(yv, nu_, mu_, sg_)))
    best = None
    for nu0 in (3, 30):
        r = optimize.minimize(nll, [nu0, np.mean(yv), np.std(yv)], method="Nelder-Mead",
                              options=dict(xatol=1e-6, fatol=1e-6, maxiter=4000))
        if best is None or r.fun < best.fun: best = r
    nu_, mu_, sg_ = best.x
    return dict(nu=float(nu_), mu=float(mu_), sigma=float(abs(sg_)), nll=float(best.fun),
                ll=stats.t.logpdf(yv, nu_, mu_, abs(sg_)))

def spliced_logpdf(yv, mu_, sigma_, xi, beta, u):
    w = float(stats.norm.sf((u - mu_) / sigma_))
    ll = np.empty(len(yv)); bod = yv <= u
    ll[bod] = stats.norm.logpdf(yv[bod], mu_, sigma_)
    ll[~bod] = math.log(w) + stats.genpareto.logpdf(yv[~bod] - u, c=xi, scale=beta)
    return ll

def fit_spliced(yv, q=0.90):
    u = float(np.quantile(yv, q))
    def nll(p):
        mu_, ls, xi, lbeta = p
        sg = math.exp(ls); be = math.exp(lbeta)
        if sg <= 1e-6 or be <= 1e-6 or xi <= -0.9 or xi > 1.5: return 1e10
        ll = spliced_logpdf(yv, mu_, sg, xi, be, u)
        if not np.all(np.isfinite(ll)): return 1e10
        return -float(np.sum(ll))
    best = None
    for x0 in [(np.mean(yv), math.log(np.std(yv)), 0.1, math.log(0.5 * np.std(yv))),
               (np.mean(yv), math.log(np.std(yv)), -0.1, math.log(0.5 * np.std(yv)))]:
        r = optimize.minimize(nll, x0, method="Nelder-Mead",
                              options=dict(xatol=1e-6, fatol=1e-6, maxiter=8000))
        if best is None or r.fun < best.fun: best = r
    mu_, ls, xi, lbeta = best.x
    sg = math.exp(ls); be = math.exp(lbeta)
    return dict(mu=float(mu_), sigma=float(sg), xi=float(xi), beta=float(be), u=float(u),
                nll=float(best.fun), ll=spliced_logpdf(yv, mu_, sg, xi, be, u))

def vuong(ll1, ll2, k1, k2):
    d = np.asarray(ll1) - np.asarray(ll2); n_ = len(d)
    m = float(d.mean()); s = float(d.std(ddof=1))
    if s <= 0: return dict(z=float("nan"), p=1.0, z_aic=float("nan"), p_aic=1.0, p1=1.0)
    z = m / (s / math.sqrt(n_))
    z_aic = (m - (k1 - k2) / n_) / (s / math.sqrt(n_))
    return dict(z=float(z), p=float(2 * (1 - stats.norm.cdf(abs(z)))),
                p_one=float(stats.norm.cdf(z)),      # direction: model1 better if z>0
                z_aic=float(z_aic), p_aic=float(2 * (1 - stats.norm.cdf(abs(z_aic)))),
                p_aic_one=float(stats.norm.cdf(z_aic)), n=int(n_))

mu_n, sd_n, ll_n = norm_logpdf(y)
a_n = 4 - 2 * float(np.sum(ll_n))
fitT = fit_t(y)
a_t = 6 + 2 * fitT["nll"]              # nll = -loglik, AIC = 2k + 2*nll
v_t = vuong(fitT["ll"], ll_n, 3, 2)     # positive z => t better (heavier)
fitS = fit_spliced(y)
a_sp = 8 + 2 * fitS["nll"]
v_sp = vuong(fitS["ll"], ll_n, 4, 2)
RES["model_comparison"] = dict(
    n=n, lognormal=dict(mu=mu_n, sigma=sd_n, nll=float(np.sum(ll_n)), aic=float(a_n)),
    student_t=dict(nu=fitT["nu"], mu=fitT["mu"], sigma=fitT["sigma"], nll=fitT["nll"], aic=float(a_t),
                   dAIC=float(a_t - a_n), LR=float(2 * (np.sum(fitT["ll"]) - np.sum(ll_n))),
                   vuong_vs_lognormal=v_t),
    spliced=dict(xi=fitS["xi"], beta=fitS["beta"], u=fitS["u"], nll=fitS["nll"], aic=float(a_sp),
                 dAIC=float(a_sp - a_n), vuong_vs_lognormal=v_sp))
log("  lognormal AIC=%.2f (mu=%.4f sd=%.4f)" % (a_n, mu_n, sd_n))
log("  t: nu=%.1f dAIC=%+.2f LR=%.2f Vuong z=%.2f p=%.3f"
    % (fitT["nu"], a_t - a_n, 2 * (np.sum(fitT["ll"]) - np.sum(ll_n)), v_t["z"], v_t["p"]))
log("  spliced: xi=%+.3f beta=%.3f u=%.3f dAIC=%+.2f Vuong z=%.2f p=%.3f"
    % (fitS["xi"], fitS["beta"], fitS["u"], a_sp - a_n, v_sp["z"], v_sp["p"]))

# t-model tail index: xi_t = 1/nu ; bootstrap CI for nu
log("\n=== Student-t tail index (xi_t = 1/nu) ===")
Bnu = int(os.environ.get("W1_BNU", "60"))
t_fit_main = fitT["nu"]
nus = []
for b in range(Bnu):
    idx = rng.integers(0, n, n)
    try:
        ft = fit_t(y[idx]); nus.append(ft["nu"])
    except Exception:
        pass
nus = np.array(nus)
xi_t = 1.0 / t_fit_main
nu_ci = [float(np.quantile(nus, 0.05)), float(np.quantile(nus, 0.95))]
xi_t_ci = [1.0 / nu_ci[1], 1.0 / nu_ci[0]]
RES["t_tail"] = dict(nu=t_fit_main, xi_t=float(xi_t), nu_se=float(nus.std(ddof=1)),
                     nu_ci90=nu_ci, xi_t_ci90=[float(v) for v in xi_t_ci],
                     lognormal_dAIC=float(a_t - a_n), vuong_p=float(v_t["p"]),
                     note="xi_t = 1/nu is the asymptotic tail index implied by a Student-t log-tail")
log("  nu=%.1f  xi_t=1/nu=%.3f  bootstrap 90%% CI nu=[%.1f,%.1f] -> xi_t in [%.3f,%.3f]"
    % (t_fit_main, xi_t, nu_ci[0], nu_ci[1], xi_t_ci[0], xi_t_ci[1]))

# =============================================================== goodness of fit / max test
def ks_norm_stat(yv, m, s):
    ys = np.sort(np.asarray(yv, float)); nn = len(ys)
    cdf = stats.norm.cdf(ys, m, s)
    ii = np.arange(1, nn + 1) / nn
    return float(max(np.max(ii - cdf), np.max(cdf - (ii - 1.0 / nn))))
ks_stat = ks_norm_stat(y, mu, sd)
shp = stats.shapiro(y)
# parametric bootstrap p for KS
Bks = 400; ks_boot = []
for b in range(Bks):
    yb = rng.normal(mu, sd, n)
    mb, sb = float(yb.mean()), float(yb.std(ddof=1))
    ks_boot.append(ks_norm_stat(yb, mb, sb))
ks_pboot = (1.0 + float(np.sum(np.array(ks_boot) >= ks_stat))) / (Bks + 1.0)
zmax = (float(y.max()) - mu) / sd
p_max_analytic = 1.0 - float(stats.norm.cdf(zmax)) ** n
zmax_sim = np.array([(np.max(rng.normal(mu, sd, n)) - mu) / sd for _ in range(500)])
p_max_boot = (1.0 + float(np.sum(zmax_sim >= zmax))) / (len(zmax_sim) + 1.0)
# tail-count table: observed vs lognormal-expected counts above mu + z0*sd
tail_tab = []
for z0 in (2.0, 2.5, 3.0, 3.5, 4.0, 4.5):
    thr = mu + z0 * sd
    obs_k = int(np.sum(y > thr))
    exp_k = n * float(stats.norm.sf(z0))
    p_up = float(stats.poisson.sf(obs_k - 1, exp_k)) if exp_k > 0 else 0.0
    tail_tab.append(dict(z0=z0, thr=float(thr), obs=obs_k, exp=float(exp_k), p_poisson_upper=p_up))
RES["tail_counts"] = tail_tab
log("  tail counts (y > mu+z0*sd): " + " | ".join("z=%.1f obs=%d exp=%.1f" % (t["z0"], t["obs"], t["exp"]) for t in tail_tab))
RES["gof"] = dict(ks_D=float(ks_stat), ks_p_bootstrap=ks_pboot,
                  shapiro_W=float(shp.statistic), shapiro_p=float(shp.pvalue),
                  y_max=float(y.max()), z_max=float(zmax), p_max_analytic=float(p_max_analytic),
                  p_max_bootstrap=float(p_max_boot),
                  top5=[dict(N=int(Narr[i]), c=float(carr[i]), y=float(y[i]), z=float((y[i] - mu) / sd))
                        for i in np.argsort(y)[::-1][:5]])
log("\n=== goodness of fit / maximum ===")
log("  KS vs lognormal D=%.4f (bootstrap p=%.3f); Shapiro p=%.3g" % (ks_stat, ks_pboot, shp.pvalue))
log("  y_max=%.4f (N=%d) z_max=%.2f  p_max(analytic)=%.3g p_max(bootstrap)=%.3f"
    % (y.max(), Narr[int(np.argmax(y))], zmax, p_max_analytic, p_max_boot))

# =============================================================== tail stability splits
log("\n=== tail stability: split by N ===")
def cal_p_for(yv, q, Bsim=None):
    Bsim = Bsim or int(os.environ.get("W1_BSPLIT", "300"))
    """calibrated one-sided p of xi_hat at threshold q for a sample yv (lognormal null)."""
    try:
        f = gpd_lr0(thr_exceed(yv, q))
    except Exception:
        return dict(xi=float("nan"), p=float("nan"), n_u=0)
    xs = []
    for b in range(Bsim):
        try: xs.append(gpd_fit(thr_exceed(rng.normal(mu, sd, len(yv)), q))[0])
        except Exception: pass
    xs = np.array(xs)
    return dict(xi=f["xi"], p=(1.0 + float(np.sum(xs >= f["xi"]))) / (len(xs) + 1.0), n_u=f["n_u"])

split = {}
for name, mask in (("lowN", Narr <= np.median(Narr)), ("highN", Narr > np.median(Narr))):
    yv = y[mask]
    ent = dict(n=int(mask.sum()), q90=cal_p_for(yv, 0.90), q95=cal_p_for(yv, 0.95))
    split[name] = ent
    log("  %s: n=%d  q90 xi=%+.3f p=%.3f | q95 xi=%+.3f p=%.3f"
        % (name, ent["n"], ent["q90"]["xi"], ent["q90"]["p"], ent["q95"]["xi"], ent["q95"]["p"]))
RES["split_N"] = split

# robustness: drop top-k points
drop = {}
for kk in (0, 1, 2, 3):
    idx = np.argsort(y)[::-1][kk:]
    yv = y[idx]
    f90 = gpd_lr0(thr_exceed(yv, 0.90)); f95 = gpd_lr0(thr_exceed(yv, 0.95))
    nb = 150
    p90 = float(np.mean([gpd_fit(thr_exceed(rng.normal(mu, sd, len(yv)), 0.90))[0] >= f90["xi"] for _ in range(nb)]))
    p95 = float(np.mean([gpd_fit(thr_exceed(rng.normal(mu, sd, len(yv)), 0.95))[0] >= f95["xi"] for _ in range(nb)]))
    p90_sp = float(np.mean(sim_xi_sp[:, 4][np.isfinite(sim_xi_sp[:, 4])] >= f90["xi"]))
    p95_sp = float(np.mean(sim_xi_sp[:, 5][np.isfinite(sim_xi_sp[:, 5])] >= f95["xi"]))
    drop["drop%d" % kk] = dict(n=int(len(yv)), xi_q90=f90["xi"], p_q90=p90, p_q90_sp=p90_sp,
                               xi_q95=f95["xi"], p_q95=p95, p_q95_sp=p95_sp,
                               LR_q90=f90["LR"], LR_q95=f95["LR"])
    log("  drop top %d: n=%d q90 xi=%+.3f p_LN=%.3f p_SP=%.3f | q95 xi=%+.3f p_LN=%.3f p_SP=%.3f"
        % (kk, len(yv), f90["xi"], p90, p90_sp, f95["xi"], p95, p95_sp))
RES["drop_top"] = drop

# =============================================================== T / dt checks (if files present)
def load_check(fn):
    p = os.path.join(OUT, fn)
    out = {}
    if os.path.exists(p):
        for line in open(p):
            try: r = json.loads(line)
            except Exception: continue
            out[int(r["N"])] = r
    return out

def load_u1_check(fn):
    p = os.path.join(ROOT, fn)
    out = {}
    if os.path.exists(p):
        for line in open(p):
            try: r = json.loads(line)
            except Exception: continue
            out[int(r["N"])] = r
    return out

checks = {}
tc = load_check("tcheck_T20_dt01.jsonl")
tc10 = load_check("tcheck_T10_redone.jsonl")
TC_SRC = "w1 本轮新算"
if not tc:
    tc = load_u1_check("u1/out/recheck_T20_dt01.jsonl")
    TC_SRC = "u1 已验收的 T=20 复核数据（24 点；按大 rho 优先抽样，非随机，故同时检验比值与 y10 的相关性）"
if tc:
    pairs = []
    for N, r in tc.items():
        ref = tc10.get(N) or recs.get(N)
        if ref is not None:
            pairs.append((N, ref["c"], r["c"]))
    if pairs:
        rat = np.array([b / a for _, a, b in pairs])
        Ns_ = np.array([N for N, _, _ in pairs])
        y10 = np.array([math.log(a) for _, a, _ in pairs])
        rho, prho = stats.spearmanr(Ns_, rat)
        rho2, prho2 = stats.spearmanr(y10, rat)
        checks["T20"] = dict(n=len(pairs), ratio_mean=float(rat.mean()), ratio_sd=float(rat.std(ddof=1)), source=TC_SRC,
                             ratio_min=float(rat.min()), ratio_max=float(rat.max()),
                             mean_shift_log=float(np.log(rat).mean()),
                             spearman_ratio_vs_N=float(rho), p_vs_N=float(prho),
                             spearman_ratio_vs_y10=float(rho2), p_vs_y10=float(prho2),
                             pairs=[dict(N=N, c10=a, c20=b, ratio=b / a) for N, a, b in pairs])
        log("\n=== T=10 vs T=20 (%d paired points) ===" % len(pairs))
        log("  c20/c10: mean=%.4f sd=%.4f range=[%.3f,%.3f]; mean log shift=%+.4f"
            % (rat.mean(), rat.std(ddof=1), rat.min(), rat.max(), np.log(rat).mean()))
        log("  Spearman(ratio, N)=%+.3f p=%.3f ; Spearman(ratio, y10)=%+.3f p=%.3f"
            % (rho, prho, rho2, prho2))
dc = load_check("dtcheck_dt02.jsonl")
dc10 = load_check("dtcheck_dt01.jsonl")
if dc:
    pairs = [(N, (dc10.get(N) or recs.get(N))["c"], r["c"]) for N, r in dc.items()
             if (N in dc10 or N in recs)]
    if pairs:
        rat = np.array([b / a for _, a, b in pairs])
        checks["dt02"] = dict(n=len(pairs), ratio_mean=float(rat.mean()), ratio_sd=float(rat.std(ddof=1)),
                              ratio_min=float(rat.min()), ratio_max=float(rat.max()),
                              pairs=[dict(N=N, c01=a, c02=b, ratio=b / a) for N, a, b in pairs])
        log("\n=== dt=0.1 vs dt=0.2 (%d paired points) ===" % len(pairs))
        log("  c(dt=.2)/c(dt=.1): mean=%.4f sd=%.4f range=[%.3f,%.3f]"
            % (rat.mean(), rat.std(ddof=1), rat.min(), rat.max()))
d5 = load_check("dtcheck_dt005.jsonl")
if d5:
    pairs = [(N, (recs.get(N) or load_check("dtcheck_dt01.jsonl").get(N))["c"], r["c"])
             for N, r in d5.items() if (N in recs or N in load_check("dtcheck_dt01.jsonl"))]
    if pairs:
        rat = np.array([b / a for _, a, b in pairs])
        checks["dt005"] = dict(n=len(pairs), ratio_mean=float(rat.mean()), ratio_sd=float(rat.std(ddof=1)),
                               pairs=[dict(N=N, c01=a, c005=b, ratio=b / a) for N, a, b in pairs])
        log("\n=== dt=0.1 vs dt=0.05 (%d paired points) ===" % len(pairs))
        log("  c(dt=.05)/c(dt=.1): mean=%.4f sd=%.4f" % (rat.mean(), rat.std(ddof=1)))
if not d5:
    # fall back to u1's existing T=20 dt=0.05 recheck vs T=20 dt=0.1 (dt resolution at fixed T)
    d5u = load_u1_check("u1/out/recheck_T20_dt005.jsonl")
    if d5u and tc:
        pairs = [(N, tc[N]["c"], r["c"]) for N, r in d5u.items() if N in tc]
        if pairs:
            rat = np.array([b / a for _, a, b in pairs])
            checks["dt005_T20fixed"] = dict(n=len(pairs), ratio_mean=float(rat.mean()),
                                            ratio_sd=float(rat.std(ddof=1)),
                                            pairs=[dict(N=N, c_dt01=a, c_dt005=b, ratio=b / a) for N, a, b in pairs])
            log("\n=== dt 分辨率（T=20 固定，dt=0.1 vs 0.05，%d 点）===" % len(pairs))
            log("  c(dt=.05)/c(dt=.1): mean=%.5f sd=%.5f" % (rat.mean(), rat.std(ddof=1)))
RES["checks"] = checks

# =============================================================== verdict per pre-registration
log("\n=== PRE-REGISTERED VERDICT ===")
glob = RES["global_tests"]
sig_global = glob["p_bonf"] < 0.05
xi90 = obs_tab[QS.index(0.90)]
xi95 = obs_tab[QS.index(0.95)]
cond_b = (xi90["xi"] > 0) and (xi95["xi"] > 0)
cond_c = sum(1 for t in obs_tab if t["xi"] > 0) >= 6
cond_d = False
# drop-1 global test: recompute quickly with same null mean/sd, drop largest y
try:
    y_d1 = np.sort(y)[::-1][1:]
    xs = np.array([gpd_lr0(thr_exceed(y_d1, q))["xi"] if True else np.nan for q in QS])
    means = np.array([np.nanmean(sim_xi[:, j]) for j in gi])
    sds = np.array([np.nanstd(sim_xi[:, j]) for j in gi]); sds[sds <= 0] = 1.0
    z_d1 = float(np.nanmax((xs[gi] - means) / sds))
    zsim = np.nanmax((sim_xi[:, gi] - means) / sds, axis=1)
    p_d1 = (1.0 + float(np.sum(zsim[np.isfinite(zsim)] >= z_d1))) / (np.isfinite(zsim).sum() + 1.0)
    cond_d = (3.0 * p_d1) < 0.05
    RES["verdict_extra"] = dict(p_global_xi_drop1=p_d1, z_drop1=z_d1)
except Exception:
    RES["verdict_extra"] = dict(p_global_xi_drop1=None)
# same drop-1 global test under H0' (semiparametric null)
cond_d_sp = False
try:
    y_d1 = np.sort(y)[::-1][1:]
    xs_d1 = np.array([gpd_lr0(thr_exceed(y_d1, q))["xi"] for q in QS])
    m_sp = np.array([np.nanmean(sim_xi_sp[:, j]) for j in gi])
    s_sp = np.array([np.nanstd(sim_xi_sp[:, j]) for j in gi]); s_sp[s_sp <= 0] = 1.0
    z_d1_sp = float(np.nanmax((xs_d1[gi] - m_sp) / s_sp))
    zsim_sp = np.nanmax((sim_xi_sp[:, gi] - m_sp) / s_sp, axis=1)
    p_d1_sp = (1.0 + float(np.sum(zsim_sp[np.isfinite(zsim_sp)] >= z_d1_sp))) / (np.isfinite(zsim_sp).sum() + 1.0)
    cond_d_sp = (3.0 * p_d1_sp) < 0.05
    RES["verdict_extra"]["p_global_xi_drop1_sp"] = p_d1_sp
except Exception:
    RES["verdict_extra"]["p_global_xi_drop1_sp"] = None

equiv17 = (xi90["ci90"][0] > -0.17) and (xi90["ci90"][1] < 0.17) and \
          (xi95["ci90"][0] > -0.17) and (xi95["ci90"][1] < 0.17)
not_sig = glob["p_bonf"] >= 0.05
glob_sp = RES["global_sp"]
sig_sp = glob_sp["p_bonf"] < 0.05
not_sig_sp = not sig_sp
if sig_global and sig_sp and cond_b and cond_c and cond_d and cond_d_sp:
    verdict = "XI_POS_SIGNIFICANT"
elif sig_global and not sig_sp:
    verdict = "BODY_MISFIT_TAIL_NOT_ESTABLISHED"
elif not_sig and not_sig_sp and equiv17:
    verdict = "XI_ZERO_EQUIVALENT"
else:
    verdict = "UNDETERMINED"
RES["verdict"] = dict(verdict=verdict,
                      sig_global=bool(sig_global), sig_sp=bool(sig_sp),
                      cond_b=bool(cond_b), cond_c=bool(cond_c), cond_d=bool(cond_d), cond_d_sp=bool(cond_d_sp),
                      equivalence_0p17=bool(equiv17), not_sig=bool(not_sig), not_sig_sp=bool(not_sig_sp),
                      p_bonf_ln=float(glob["p_bonf"]), p_bonf_sp=float(glob_sp["p_bonf"]),
                      xi_q90=xi90["xi"], ci90_q90=xi90["ci90"], ci95_q90=xi90["ci95"], ucb95_q90=xi90["ucb95"],
                      xi_q95=xi95["xi"], ci90_q95=xi95["ci90"], ucb95_q95=xi95["ucb95"],
                      MDE80=RES["power"]["MDE80"])
log("  GLOBAL SIGNIFICANT: lognormal null p_bonf=%.4f (%s) ; semiparametric null p_bonf=%.4f (%s)"
    % (glob["p_bonf"], "YES" if sig_global else "no", glob_sp["p_bonf"], "YES" if sig_sp else "no"))
log("  cond_b (xi>0 at q90 & q95): %s ; cond_c (>=6/8 thresholds xi>0): %s ; cond_d (drop-max robust, LN/SP): %s/%s"
    % (cond_b, cond_c, cond_d, cond_d_sp))
log("  equivalence 0 at +-0.17 (90%% CI at q90,q95 inside): %s" % equiv17)
log("  ==> VERDICT: %s" % verdict)
log("  xi(q90)=%+.3f 90%%CI=[%+.3f,%+.3f] 95%%CI=[%+.3f,%+.3f] ucb95=%+.3f"
    % (xi90["xi"], xi90["ci90"][0], xi90["ci90"][1], xi90["ci95"][0], xi90["ci95"][1], xi90["ucb95"]))
log("  xi(q95)=%+.3f 90%%CI=[%+.3f,%+.3f] ucb95=%+.3f" % (xi95["xi"], xi95["ci90"][0], xi95["ci90"][1], xi95["ucb95"]))

# required n: (i) null-distribution based CI narrowing; (ii) power scaling to xi=0.17 at 80%
req = {}
try:
    sd_null_q90 = float(h0["xi_sd"][4])          # simulated sd of xi_hat(q90) under lognormal null
    sd_null_q95 = float(h0["xi_sd"][5])
    for target in (0.17, 0.05):
        sd_need = target / 1.645                 # target 90% CI half-width -> sd
        req["CI90_halfwidth_%.2f" % target] = dict(
            from_q90=dict(n_u_need=float(xi90["n_u"] * (sd_null_q90 / sd_need) ** 2),
                          n_need=float(n * (sd_null_q90 / sd_need) ** 2)),
            from_q95=dict(n_u_need=float(xi95["n_u"] * (sd_null_q95 / sd_need) ** 2),
                          n_need=float(n * (sd_null_q95 / sd_need) ** 2)))
    # power scaling: z = z_{1-alpha} + z_{power}; z proportional to sqrt(n) at fixed xi_alt
    z95 = float(stats.norm.ppf(0.95)); z80 = float(stats.norm.ppf(0.80))
    for key, p17 in (("G_xi_sp", power["0.17"]["power_Gxi_sp"]),
                     ("G_hill_sp", power["0.17"]["power_Ghill_sp"]),
                     ("G_xi_LN", power["0.17"]["power_Gxi"]),
                     ("q90_xi_LN", power["0.17"]["power_q90_xi"])):
        p17 = min(max(float(p17), 1e-3), 1 - 1e-3)
        z17 = float(stats.norm.ppf(p17))
        lam17 = z95 + z17
        lam_need = z95 + z80
        if lam17 > 0:
            req["power80_at_xi0.17_%s" % key] = dict(power_at_current_n=float(p17),
                                                      n_need=float(n * (lam_need / lam17) ** 2))
    RES["required_n"] = req
    log("  required n estimates: %s" % json.dumps(req))
except Exception as ex:
    log("  required-n computation failed: %r" % (ex,))
except Exception:
    pass

RES["meta"] = dict(runtime_s=float(time.time() - T0), generated=time.strftime("%Y-%m-%d %H:%M:%S"))
with open(os.path.join(OUT, "data_used.json"), "w") as f:
    json.dump(dict(N=[int(v) for v in Narr], c=[float(v) for v in carr],
                   y=[float(v) for v in y], src=[str(v) for v in srca]), f)
with open(os.path.join(OUT, "analysis.json"), "w") as f:
    json.dump(RES, f, indent=1, default=float)

# text summary
lines = []
lines.append("w1 tail-index analysis  n=%d  runtime %.0fs" % (n, time.time() - T0))
lines.append("composition: " + json.dumps(comp))
lines.append("")
lines.append("GPD threshold scan (observed):")
for t in obs_tab:
    lines.append("  q=%.3f n_u=%3d xi=%+.3f [%+.2f,%+.2f] ucb95=%+.2f LR=%.2f xi_dropmax=%+.3f"
                 % (t["q"], t["n_u"], t["xi"], t["ci95"][0], t["ci95"][1], t["ucb95"], t["LR"],
                    t["xi_dropmax"]))
lines.append("")
lines.append("calibrated p (one-sided, vs lognormal null B=%d):" % B)
for e in cal:
    lines.append("  q=%.3f xi=%+.3f p_xi=%.3f | LR=%.2f p_LR=%.3f"
                 % (e["q"], e["xi"], e["p_xi_cal"], e["LR"], e["p_LR_cal"]))
lines.append("global tests: G_xi p=%.3f z=%.2f | G_LR p=%.3f z=%.2f | G_hill p=%.3f z=%.2f | p_bonf=%.3f"
             % (G_xi["p"], G_xi["z_obs"], G_LR["p"], G_LR["z_obs"], G_hill["p"], G_hill["z_obs"],
                glob["p_bonf"]))
lines.append("calibrated p (one-sided, vs semiparametric null H0' B=%d):" % BSP)
for e in cal_sp:
    lines.append("  q=%.3f xi=%+.3f p_xi=%.3f | LR=%.2f p_LR=%.3f"
                 % (e["q"], e["xi"], e["p_xi_cal"], e["LR"], e["p_LR_cal"]))
lines.append("global tests H0': G_xi p=%.3f z=%.2f | G_LR p=%.3f z=%.2f | G_hill p=%.3f z=%.2f | p_bonf=%.3f"
             % (G_xi_sp["p"], G_xi_sp["z_obs"], G_LR_sp["p"], G_LR_sp["z_obs"], G_hill_sp["p"],
                G_hill_sp["z_obs"], glob_sp["p_bonf"]))
lines.append("power: " + json.dumps(power))
lines.append("MDE80: " + json.dumps(RES["power"]["MDE80"]))
lines.append("model comparison: lognormal AIC=%.2f, t dAIC=%+.2f Vuong p=%.3f, spliced xi=%+.3f dAIC=%+.2f Vuong p=%.3f"
             % (a_n, a_t - a_n, v_t["p"], fitS["xi"], a_sp - a_n, v_sp["p"]))
lines.append("GOF: KS D=%.4f p_boot=%.3f, Shapiro p=%.3g, z_max=%.2f p_max_boot=%.3f"
             % (ks_stat, ks_pboot, shp.pvalue, zmax, p_max_boot))
lines.append("VERDICT: %s" % verdict)
lines.append("xi(q90)=%+.3f 90%%CI=[%+.3f,%+.3f] ucb95=%+.3f ; xi(q95)=%+.3f 90%%CI=[%+.3f,%+.3f]"
             % (xi90["xi"], xi90["ci90"][0], xi90["ci90"][1], xi90["ucb95"],
                xi95["xi"], xi95["ci90"][0], xi95["ci90"][1]))
open(os.path.join(OUT, "analysis_summary.txt"), "w").write("\n".join(lines) + "\n")
log("\nwrote %s (%.0fs total)" % (os.path.join(OUT, "analysis.json"), time.time() - T0))
