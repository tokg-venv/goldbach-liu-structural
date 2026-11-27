"""s3/analyze_stats.py -- Does the limit cbar* = lim ||T_N||/delta_N exist?

Re-analysis of the 295-point cbar dataset (h2/c/data/combined.csv + scan JSONL)
with emphasis on:
  (S1) log-N binning: mean and DISPERSION vs N; shrinkage tests;
  (S2) distributional stationarity (convergence in distribution vs constant);
  (S3) log-normality / shape of the fluctuation law;
  (S4) arithmetic-covariate and neighbour-independence diagnostics;
  (S5) (S)-threshold accounting in *h-units* (the h8 lesson).

Output: s3/out/stats.json + stdout tables.
"""
import os, sys, json, math
import numpy as np
from scipy import stats

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "sprint", "C"))
OUT = os.path.join(ROOT, "s3", "out")
os.makedirs(OUT, exist_ok=True)

rng = np.random.default_rng(20261126)
RES = {}

# ---------------------------------------------------------------- load
rows = []
with open(os.path.join(ROOT, "h2/c/data/combined.csv")) as f:
    hdr = f.readline().strip().split(",")
    for line in f:
        rows.append(dict(zip(hdr, line.strip().split(","))))
import csv as _csv
data = []
for r in rows:
    data.append(dict(N=float(r["N"]), c=float(r["c"]), S=float(r["S"]),
                     dt=float(r["dt"]), omega=int(float(r["omega"])),
                     sqfree=int(float(r["sqfree"])), maxp=float(r["maxp"])))
# merge full records from scan jsonl
jrec = {}
for fn in ["scan_S1.jsonl", "scan_S2.jsonl", "scan_S3.jsonl", "scan_S4.jsonl"]:
    p = os.path.join(ROOT, "h2/c/data", fn)
    for line in open(p):
        rr = json.loads(line); jrec[int(rr["N"])] = rr
for d in data:
    d["full"] = jrec.get(int(d["N"]))
# --- de-duplicate: 7 N appear twice (re-measurements, mostly dt=0.2 vs 0.1); keep min dt
by_N = {}
for d in data:
    n = int(d["N"])
    if n not in by_N or d["dt"] < by_N[n]["dt"]:
        by_N[n] = d
# noise estimate from duplicate pairs (measurement reproducibility)
duppairs = []
_g = {}
for d in data:
    _g.setdefault(int(d["N"]), []).append(d)
for n, v in _g.items():
    if len(v) > 1:
        cs = [x["c"] for x in v]
        duppairs.append((n, max(cs) - min(cs), [x["dt"] for x in v]))
data_unique = [by_N[n] for n in sorted(by_N)]
print("de-dup: %d rows -> %d unique N" % (len(data), len(data_unique)))
print("duplicate-pair |dc| (measurement reproducibility):",
      ["N=%d |dc|=%.3f dt=%s" % (n, dc, dts) for n, dc, dts in duppairs])
data = data_unique
N = np.array([d["N"] for d in data]); c = np.array([d["c"] for d in data])
S = np.array([d["S"] for d in data]); dt = np.array([d["dt"] for d in data])
logN = np.log(N); logS = np.log(S)
ng = len(c)
RES["n"] = ng
RES["dup_noise"] = [(int(n), float(dc), dts) for n, dc, dts in duppairs]
RES["global"] = dict(mean=float(c.mean()), std=float(c.std(ddof=1)), median=float(np.median(c)),
                     mn=float(c.min()), mx=float(c.max()),
                     P_gt1=float((c > 1).mean()), skew=float(stats.skew(c)),
                     kurt=float(stats.kurtosis(c)),
                     logmean=float(np.log(c).mean()), logstd=float(np.log(c).std(ddof=1)),
                     geomean=float(np.exp(np.log(c).mean())))
print("=== GLOBAL (n=%d) ===" % ng)
for k, v in RES["global"].items(): print("  %-8s %.6g" % (k, v))
print("  dt counts:", {float(x): int((dt == x).sum()) for x in np.unique(dt)})

# ---------------------------------------------------------------- (S) thresholds in h units
# delta_N = sqrt(S/N) log(N)^1.5 ; Theta(h) = 1/(2 sqrt(eta(1-eta))), eta = h^2 (logN)^3/(N S)
delta = np.sqrt(S / N) * logN ** 1.5
G = S / delta  # = sqrt(N S)/log(N)^{3/2}
hs = np.log(np.maximum(logN, math.e))                     # h(N)=loglog N  (the paper's natural choice)
loglog = np.log(logN)
eta_ll = np.minimum(hs ** 2 * logN ** 3 / (N * S), 0.25)   # capped at 1/4 (inadmissible -> tightest)
Theta_ll = 1.0 / (2.0 * np.sqrt(eta_ll * (1.0 - eta_ll)))
rho_ll = c / Theta_ll
# largest admissible h per point (solve eta = h^2 L^3/(NS) <= 1/4  and  ||T|| <= S/(2h sqrt(1-eta)))
h_eta = 0.5 * np.sqrt(N * S / logN ** 3)          # eta<=1/4 boundary ; G/2
h_norm = G / (2.0 * c)                            # conservative (sqrt(1-eta)>=0.866 -> true max is <= this)
frac_fail_ll = float((c > Theta_ll).mean())
RES["threshold"] = dict(
    G_range=[float(G.min()), float(G.max())],
    Theta_ll_min=float(Theta_ll.min()), Theta_ll_max=float(Theta_ll.max()),
    frac_c_gt_Theta_ll=frac_fail_ll,
    frac_c_gt_1547=float((c > 1.1547005383792517).mean()),
    h_eta_range=[float(h_eta.min()), float(h_eta.max())],
    h_norm_range=[float(h_norm.min()), float(h_norm.max())],
    h_norm_over_loglog=[float((h_norm / hs).min()), float(npar := (h_norm / hs).mean()), float((h_norm / hs).max())],
)
print("\n=== (S) threshold accounting ===")
print("  Theta_ll(h=loglogN) range: %.4f .. %.4f ; frac c>Theta_ll = %.3f" %
      (Theta_ll.min(), Theta_ll.max(), frac_fail_ll))
print("  frac c>1.1547 (eta=1/4 benchmark) = %.3f" % (c > 1.1547).mean())
print("  h_norm  = S/(2 c delta):  range %.2f .. %.2f  (grows -> (S) solvable with h->inf)" %
      (h_norm.min(), h_norm.max()))
print("  h_norm/loglogN: min %.3f mean %.3f max %.3f" % ((h_norm / hs).min(), (h_norm / hs).mean(), (h_norm / hs).max()))
# where does h=loglog start to work? (c<=Theta_ll)
for lo in [0, 1e4, 2e4, 2.5e4, 3e4, 5e4]:
    m = N >= lo
    if m.sum():
        print("   N>=%6.0f : n=%3d  frac pass=%.2f  worst rho=%.3f" %
              (lo, m.sum(), (rho_ll[m] <= 1).mean(), rho_ll[m].max()))

# ---------------------------------------------------------------- (S1) log-N binning
def binstats(mask, nb=10):
    idx = np.where(mask)[0]
    idx = idx[np.argsort(logN[idx])]
    out = []
    for k in range(nb):
        a, b = int(k * len(idx) / nb), int((k + 1) * len(idx) / nb)
        sel = idx[a:b]
        if len(sel) < 3: continue
        cc = c[sel]
        out.append(dict(n=int(len(sel)), Nlo=float(N[sel].min()), Nhi=float(N[sel].max()),
                        logNmid=float(np.median(logN[sel])),
                        mean=float(cc.mean()), std=float(cc.std(ddof=1)),
                        sem=float(cc.std(ddof=1) / math.sqrt(len(cc))),
                        median=float(np.median(cc)),
                        mad=float(np.median(np.abs(cc - np.median(cc)))),
                        iqr=float(np.subtract(*np.percentile(cc, [75, 25]))),
                        skew=float(stats.skew(cc)), kurt=float(stats.kurtosis(cc)),
                        p_gt_theta=float((cc > Theta_ll[sel]).mean())))
    return out

def shrink_tests(mask, tag):
    """Tests for shrink of dispersion with N. Returns dict."""
    idx = np.where(mask)[0]
    x, y = logN[idx], c[idx]
    out = {}
    # 1) bin std slope (log std vs log N)
    bins = binstats(mask, nb=8)
    bx = np.array([b["logNmid"] for b in bins]); bs = np.array([b["std"] for b in bins])
    bn = np.array([b["n"] for b in bins])
    w = bn / bn.sum()
    # weighted least squares
    X = np.vstack([np.ones_like(bx), bx]).T
    W = np.diag(w)
    beta = np.linalg.solve(X.T @ W @ X, X.T @ W @ bs)
    resid = bs - X @ beta
    dof = max(len(bx) - 2, 1)
    s2 = float((w * resid ** 2).sum() / (w.sum() * dof / len(bx)))
    cov = s2 * np.linalg.inv(X.T @ W @ X / w.sum())
    out["std_slope_blogN"] = float(beta[1]); out["std_slope_se"] = float(math.sqrt(cov[1, 1]))
    # 2) Levene / Brown-Forsythe across quartiles of log N
    q = np.quantile(x, [0.25, 0.5, 0.75])
    groups = [y[x <= q[0]], y[(x > q[0]) & (x <= q[1])], y[(x > q[1]) & (x <= q[2])], y[x > q[2]]]
    try:
        lev = stats.levene(*groups, center="median")
        out["levene_stat"] = float(lev.statistic); out["levene_p"] = float(lev.pvalue)
    except Exception as e:
        out["levene_err"] = repr(e)
    # 3) Spearman of |c-m| vs logN (m = global median)
    m = np.median(y)
    out["spearman_absdev_logN"] = float(stats.spearmanr(np.abs(y - m), x).statistic)
    out["spearman_absdev_logN_p"] = float(stats.spearmanr(np.abs(y - m), x).pvalue)
    # 4) variance ratio lowest quarter vs highest quarter
    v1, v2 = y[x <= q[0]].var(ddof=1), y[x > q[2]].var(ddof=1)
    F = v1 / v2
    out["var_ratio_low_over_high"] = float(F)
    out["F_p_two_sided"] = float(2 * min(stats.f.cdf(F, len(groups[0]) - 1, len(groups[-1]) - 1),
                                         1 - stats.f.cdf(F, len(groups[0]) - 1, len(groups[-1]) - 1)))
    # 5) power: sigma(N)=sigma0*N^-gamma; profile likelihood grid
    def nll(gamma):
        s = y * (N[idx] ** gamma)
        mu, sd = s.mean(), s.std(ddof=1)
        return len(s) * math.log(sd) - gamma * x.sum()
    gam = np.linspace(-0.5, 0.5, 2001)
    ll = np.array([-nll(g) for g in gam])
    ll -= ll.max()
    ok = gam[ll > -0.5 * 3.841]   # ~95% CI via profile likelihood
    out["gamma_hat"] = float(gam[int(np.argmax(ll))])
    out["gamma_CI95"] = [float(ok.min()), float(ok.max())] if len(ok) else None
    # 6) trend of mean: OLS mean ~ logN per point
    sl, ic, r, p, se = stats.linregress(x, y)
    out["mean_slope_dc_dlogN"] = float(sl); out["mean_slope_se"] = float(se); out["mean_slope_p"] = float(p)
    out["bins"] = bins
    return out

RES["bin_all"] = binstats(np.ones(ng, bool), nb=10)
print("\n=== (S1) log-N binning: ALL points (equal count, 10 bins) ===")
print("  bin  n  Nlo     Nhi      mean   std    sem   med    IQR   p>Theta_ll")
for i, b in enumerate(RES["bin_all"]):
    print("  %2d %3d %7.0f %7.0f  %.3f %.3f %.3f %.3f %.3f  %.2f" %
          (i, b["n"], b["Nlo"], b["Nhi"], b["mean"], b["std"], b["sem"], b["median"], b["iqr"], b["p_gt_theta"]))

two_p = np.array([d["full"] is not None and len(d["full"]["fac"]) == 2 and d["full"]["fac"][0] == [2, 1] for d in data])
# 2p family: N=2p with p odd prime ; also include existing points identified by omega==2 & S~1.3203
two_p = np.array([abs(s - 1.32032) < 1e-3 and om == 2 for s, om in zip(S, np.array([d["omega"] for d in data]))])
print("  2p family identified: n=%d" % two_p.sum())
RES["n_2p"] = int(two_p.sum())
RES["bin_2p"] = binstats(two_p, nb=8)
print("\n=== (S1b) log-N binning: 2p family only (constant S=2C2) ===")
print("  bin  n  Nlo     Nhi      mean   std    sem   med    IQR")
for i, b in enumerate(RES["bin_2p"]):
    print("  %2d %3d %7.0f %7.0f  %.3f %.3f %.3f %.3f %.3f" %
          (i, b["n"], b["Nlo"], b["Nhi"], b["mean"], b["std"], b["sem"], b["median"], b["iqr"]))

RES["shrink_all"] = shrink_tests(np.ones(ng, bool), "all")
RES["shrink_2p"] = shrink_tests(two_p, "2p")
RES["shrink_dt01"] = shrink_tests(dt < 0.15, "dt01")
for tag in ["shrink_all", "shrink_2p", "shrink_dt01"]:
    s = RES[tag]
    print("\n=== %s : shrink tests ===" % tag)
    print("  std vs logN slope = %+.4f +- %.4f  (negative => shrinking)" % (s["std_slope_blogN"], s["std_slope_se"]))
    print("  Levene %.3f p=%.3f ; Spearman |c-med|~logN rho=%+.3f p=%.3f" %
          (s["levene_stat"], s["levene_p"], s["spearman_absdev_logN"], s["spearman_absdev_logN_p"]))
    print("  var(low)/var(high) quarter = %.3f  F p=%.3f" % (s["var_ratio_low_over_high"], s["F_p_two_sided"]))
    print("  sigma(N)=sigma0*N^-gamma : gamma_hat=%+.3f  95%%CI=[%+.3f,%+.3f]" %
          (s["gamma_hat"], s["gamma_CI95"][0], s["gamma_CI95"][1]))
    print("  mean slope d c/dlogN = %+.4f +- %.4f (p=%.3f)" % (s["mean_slope_dc_dlogN"], s["mean_slope_se"], s["mean_slope_p"]))

# ---------------------------------------------------------------- (S2) distributional stationarity
def ksstation(mask, tag):
    idx = np.where(mask)[0]; idx = idx[np.argsort(logN[idx])]
    k = len(idx); a, b = idx[: k // 3], idx[-k // 3:]
    out = {}
    for arr, nm in [(c, "c"), (np.log(c), "logc")]:
        ks = stats.ks_2samp(arr[a], arr[b])
        out[nm + "_KS"] = float(ks.statistic); out[nm + "_KS_p"] = float(ks.pvalue)
    out["welch_t_p"] = float(stats.ttest_ind(c[a], c[b], equal_var=False).pvalue)
    out["levene_p_thirds"] = float(stats.levene(c[a], c[b], center="median").pvalue)
    out["mean_lo"] = float(c[a].mean()); out["mean_hi"] = float(c[b].mean())
    out["std_lo"] = float(c[a].std(ddof=1)); out["std_hi"] = float(c[b].std(ddof=1))
    return out

RES["station_all"] = ksstation(np.ones(ng, bool), "all")
RES["station_2p"] = ksstation(two_p, "2p")
for tag in ["station_all", "station_2p"]:
    s = RES[tag]
    print("\n=== (S2) %s : lowest-third vs highest-third N ===" % tag)
    print("  mean %.3f vs %.3f ; std %.3f vs %.3f ; Welch p=%.3f ; Levene p=%.3f" %
          (s["mean_lo"], s["mean_hi"], s["std_lo"], s["std_hi"], s["welch_t_p"], s["levene_p_thirds"]))
    print("  KS(c) D=%.3f p=%.3f ; KS(logc) D=%.3f p=%.3f" %
          (s["c_KS"], s["c_KS_p"], s["logc_KS"], s["logc_KS_p"]))

# ---------------------------------------------------------------- (S3) log-normality
def lognorm_tests(mask, tag):
    idx = np.where(mask)[0]; y = c[idx]; ly = np.log(y)
    out = dict(n=int(len(y)))
    sw = stats.shapiro(y); swl = stats.shapiro(ly)
    out["shapiro_c"] = [float(sw.statistic), float(sw.pvalue)]
    out["shapiro_logc"] = [float(swl.statistic), float(swl.pvalue)]
    out["skew_c"] = float(stats.skew(y)); out["kurt_c"] = float(stats.kurtosis(y))
    out["skew_logc"] = float(stats.skew(ly)); out["kurt_logc"] = float(stats.kurtosis(ly))
    mu, sd = ly.mean(), ly.std(ddof=1)
    out["lognormal_mu"] = float(mu); out["lognormal_sigma"] = float(sd)
    out["median_implied"] = float(math.exp(mu)); out["mean_implied"] = float(math.exp(mu + sd * sd / 2))
    # parametric bootstrap KS for lognormal with estimated params
    ks = stats.kstest(y, stats.lognorm(sd, 0.0, math.exp(mu)).cdf)
    out["KS_lognormal_D"] = float(ks.statistic)
    Ns = len(y); Ds = []
    for _ in range(2000):
        sim = rng.lognormal(mu, sd, Ns)
        mu2, sd2 = np.log(sim).mean(), np.log(sim).std(ddof=1)
        Ds.append(stats.kstest(sim, stats.lognorm(sd2, 0.0, math.exp(mu2)).cdf).statistic)
    out["KS_p_bootstrap"] = float(np.mean(np.array(Ds) >= ks.statistic))
    # normal on log: bootstrap KS as well
    ksn = stats.kstest(ly, stats.norm(mu, sd).cdf)
    Dn = []
    for _ in range(2000):
        sim = rng.normal(mu, sd, Ns)
        Dn.append(stats.kstest(sim, stats.norm(sim.mean(), sim.std(ddof=1)).cdf).statistic)
    out["KS_normal_logc_D"] = float(ksn.statistic); out["KS_normal_logc_p_boot"] = float(np.mean(np.array(Dn) >= ksn.statistic))
    # QQ table for log c
    qs = np.array([0.001, 0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95, 0.99, 0.999])
    emp = np.quantile(y, qs); th = np.exp(stats.norm.ppf(qs, mu, sd))
    out["qq"] = [dict(q=float(a), emp=float(b), ln=float(dd)) for a, b, dd in zip(qs, emp, th)]
    # candidate constants (numerology guard: report only)
    gm = math.exp(ly.mean())
    cands = {"2/sqrt(pi)": 2 / math.sqrt(math.pi), "sqrt(4/pi)": math.sqrt(4 / math.pi),
             "e^{1/8}": math.exp(1 / 8), "1.1547005": 1.1547005383792517,
             "sqrt(2)/sqrt(pi/2)": math.sqrt(2) / math.sqrt(math.pi / 2),
             "pi/2 * 0.72": math.pi / 2 * 0.72}
    out["candidates"] = {k: dict(val=float(v), gm_ratio=float(gm / v), mean_ratio=float(y.mean() / v))
                         for k, v in cands.items()}
    return out

RES["lognorm_all"] = lognorm_tests(np.ones(ng, bool), "all")
RES["lognorm_2p"] = lognorm_tests(two_p, "2p")
for tag in ["lognorm_all", "lognorm_2p"]:
    s = RES[tag]
    print("\n=== (S3) %s : log-normal tests ===" % tag)
    print("  Shapiro c: W=%.4f p=%.2e | log c: W=%.4f p=%.2e" %
          (s["shapiro_c"][0], s["shapiro_c"][1], s["shapiro_logc"][0], s["shapiro_logc"][1]))
    print("  skew/kurt  c=%.3f/%.3f   log c=%.3f/%.3f" % (s["skew_c"], s["kurt_c"], s["skew_logc"], s["kurt_logc"]))
    print("  fitted lognormal mu=%.4f sigma=%.4f -> median %.4f mean %.4f" %
          (s["lognormal_mu"], s["lognormal_sigma"], s["median_implied"], s["mean_implied"]))
    print("  KS lognormal D=%.4f p_boot=%.3f ; KS normal(logc) D=%.4f p_boot=%.3f" %
          (s["KS_lognormal_D"], s["KS_p_bootstrap"], s["KS_normal_logc_D"], s["KS_normal_logc_p_boot"]))
    print("  QQ (q: emp vs lognormal):", " ".join("%g:%.2f/%.2f" % (q["q"], q["emp"], q["ln"]) for q in s["qq"][4:9]))
    print("  candidate constants:", {k: round(v["gm_ratio"], 3) for k, v in s["candidates"].items()})

# ---------------------------------------------------------------- (S4a) S-dependence + residual dispersion by bin
sl, ic, r, p, se = stats.linregress(logS, np.log(c))
bS = float(sl); seS = float(se)
res = np.log(c) - (ic + sl * logS)
RES["S_depend"] = dict(slope=float(sl), se=float(se), p=float(p), r=float(r),
                       intercept=float(ic), resid_std=float(res.std(ddof=2)))
print("\n=== (S4) cross-N dispersion structure ===")
print("  log c = a + b logS : b=%.4f +- %.4f (p=%.2e) ; resid std=%.4f" % (sl, se, p, res.std(ddof=2)))
bins = RES["bin_all"]
print("  residual std by N bin:", " ".join("%.3f" % np.std(res[np.argsort(logN)[int(k*ng/10):int((k+1)*ng/10)]], ddof=1) for k in range(10)))
# residual dispersion shrink test
idx_all = np.arange(ng)
res2 = res.copy()
def res_shrink():
    bins = []
    idx = idx_all[np.argsort(logN)]
    for k in range(8):
        a, b = int(k * ng / 8), int((k + 1) * ng / 8)
        sel = idx[a:b]; bins.append((np.median(logN[sel]), res[sel].std(ddof=1), len(sel)))
    bx = np.array([b[0] for b in bins]); bs = np.array([b[1] for b in bins]); bn = np.array([b[2] for b in bins])
    X = np.vstack([np.ones_like(bx), bx]).T; W = np.diag(bn / bn.sum())
    beta = np.linalg.solve(X.T @ W @ X, X.T @ W @ bs)
    r_ = bs - X @ beta
    s2 = float((bn / bn.sum() * r_ ** 2).sum() / (8 - 2))
    cov = s2 * np.linalg.inv(X.T @ W @ X)
    return dict(bins=[(float(a), float(b), int(cc)) for a, b, cc in bins],
                slope=float(beta[1]), se=float(math.sqrt(cov[1, 1])))
rs = res_shrink(); RES["res_shrink"] = rs
print("  S-controlled residual std by logN bin:", " ".join("%.3f" % b[1] for b in rs["bins"]))
print("  residual-std vs logN slope: %+.4f +- %.4f (negative => shrinking)" % (rs["slope"], rs["se"]))

# ---------------------------------------------------------------- (S4b) neighbour independence / variogram
order = np.argsort(N)
Ns, cs = N[order], c[order]; rs_ = res[order]; ls = logS[order]
pairs = []
for i in range(len(Ns) - 1):
    dn = Ns[i + 1] - Ns[i]
    if dn <= 0: continue
    pairs.append((dn, cs[i + 1] - cs[i], rs_[i + 1] - rs_[i]))
pairs = np.array(pairs)
print("\n=== (S4b) variogram: 2*Var(c) = %.4f ; 0.5*E[dc^2] by lag ===" % (2 * c.var(ddof=1)))
var_c = c.var(ddof=1); var_r = res.var(ddof=2)
edges = [0, 12, 25, 50, 100, 250, 600, 1500, 4000, 1e9]
for a, b in zip(edges[:-1], edges[1:]):
    m = (pairs[:, 0] > a) & (pairs[:, 0] <= b)
    if m.sum() >= 3:
        print("  dN in (%6.0f,%9.0f] : n=%3d  0.5E[dc^2]=%.4f (%.2f Var)  |0.5E[dres^2]=%.4f (%.2f Var_res)" %
              (a, b, m.sum(), 0.5 * (pairs[m, 1] ** 2).mean(), 0.5 * (pairs[m, 1] ** 2).mean() / var_c,
               0.5 * (pairs[m, 2] ** 2).mean(), 0.5 * (pairs[m, 2] ** 2).mean() / var_r))
# lag-1 correlation among 2p sorted by N
idx2 = np.where(two_p)[0]; idx2 = idx2[np.argsort(N[idx2])]
d2 = np.diff(c[idx2])
print("  2p family: mean|dc| adjacent = %.3f ; global std = %.3f ; corr lag1 = %.3f" %
      (np.abs(d2).mean(), c[idx2].std(ddof=1), np.corrcoef(c[idx2][:-1], c[idx2][1:])[0, 1]))
RES["variogram"] = dict(var_c=float(var_c), var_res=float(var_r))

# ---------------------------------------------------------------- (S4c) component diagnostics (JSONL subset)
full = np.array([d["full"] is not None for d in data])
fi = np.where(full)[0]
def arr(key):
    return np.array([d["full"][key] for d in data if d["full"] is not None], float)
cf = np.array([d["c"] for d in data if d["full"] is not None])
Nf = arr("N"); Sf = arr("S")
comp = dict(N=Nf, c=cf, nP=arr("nP"), nD=arr("nD"), nK=arr("nK"), nDK=arr("nDK"),
            trP=arr("trP"), g2max=arr("g2max"), g2mean=arr("g2mean"), g2q999=arr("g2q999"),
            ev1=arr("ev1"), ev2=arr("ev2"), ev3=arr("ev3"), alpha=arr("alpha"),
            delta=arr("delta"))
# windows for partial analysis: group by nearest 500 in logN
lN = np.log(comp["N"]); logc = np.log(comp["c"])
covs = ["nP", "nD", "nK", "nDK", "trP", "g2max", "g2mean", "g2q999", "ev2", "ev3"]
res_comp = {}
# regress log c on log of each covariate within windows (leave-one-window-out style):
win = np.round(lN / 0.8).astype(int)
res_comp["n_windows"] = int(len(np.unique(win)))
for key in covs:
    v = np.log(comp[key])
    # within-window demeaned correlation
    xd = v - np.array([np.mean(v[win == w]) for w in win])
    yd = logc - np.array([np.mean(logc[win == w]) for w in win])
    r = np.corrcoef(xd, yd)[0, 1]
    res_comp[key] = dict(within_window_r=float(r), global_r=float(np.corrcoef(v, logc)[0, 1]))
# ratio nK/nP etc
for key in ["nK", "nDK"]:
    v = np.log(comp[key] / comp["nP"])
    xd = v - np.array([np.mean(v[win == w]) for w in win])
    yd = logc - np.array([np.mean(logc[win == w]) for w in win])
    res_comp["logratio_" + key + "_nP"] = dict(within_window_r=float(np.corrcoef(xd, yd)[0, 1]),
                                               global_r=float(np.corrcoef(v, logc)[0, 1]))
# cancellation ratio and its relation to c
canc = comp["ev1"] / np.maximum(comp["nP"], comp["nDK"])
res_comp["corr_logc_cancratio"] = float(np.corrcoef(np.log(canc), logc)[0, 1])
res_comp["canc_ratio_range"] = [float(canc.min()), float(canc.max())]
# ev2/ev1 gap: is the top eigenvalue isolated?
gap = comp["ev2"] / comp["ev1"]
res_comp["gap_ev2_ev1"] = [float(gap.min()), float(gap.max())]
res_comp["corr_logc_gap"] = float(np.corrcoef(gap, logc)[0, 1])
RES["comp_diag"] = res_comp
print("\n=== (S4c) component diagnostics (JSONL subset n=%d, %d windows) ===" % (len(cf), res_comp["n_windows"]))
for k, v in res_comp.items():
    if isinstance(v, dict):
        print("  %-22s within-window r=%+.3f   global r=%+.3f" % (k, v["within_window_r"], v["global_r"]))
print("  cancellation ratio |ev1|/max(nP,nDK): %.2e .. %.2e ; corr(log c, log canc)=%+.3f" %
      (canc.min(), canc.max(), res_comp["corr_logc_cancratio"]))
print("  ev2/ev1 separation: %.3f .. %.3f ; corr(log c, gap)=%+.3f" %
      (gap.min(), gap.max(), res_comp["corr_logc_gap"]))

# ---------------------------------------------------------------- (S4d) smooth-covariate test (all 295 via csv cols)
for key, vals in [("omega", np.array([d["omega"] for d in data], float)),
                  ("maxp", np.array([d["maxp"] for d in data], float)),
                  ("sqfree", np.array([d["sqfree"] for d in data], float))]:
    logc_r = np.log(c)
    win2 = np.round(logN / 0.8).astype(int)
    v = np.log(np.maximum(vals, 1.0)) if key != "sqfree" else vals
    xd = v - np.array([np.mean(v[win2 == w]) for w in win2])
    yd = logc_r - np.array([np.mean(logc_r[win2 == w]) for w in win2])
    print("  %-8s within-window r=%+.3f  global r=%+.3f" % (key, np.corrcoef(xd, yd)[0, 1], np.corrcoef(v, logc_r)[0, 1]))

# ---------------------------------------------------------------- (S4e) dense-cluster analysis: control S, then look for residual arithmetic signal
orderN = np.argsort(N)
clusters, cur = [], [orderN[0]]
for i in range(1, len(orderN)):
    if math.log(N[orderN[i]]) - math.log(N[orderN[i - 1]]) > 0.15:
        clusters.append(cur); cur = []
    cur.append(orderN[i])
clusters.append(cur)
clusters = [cl for cl in clusters if len(cl) >= 8]
RES["clusters"] = [dict(n=len(cl), Nlo=float(N[cl].min()), Nhi=float(N[cl].max())) for cl in clusters]
print("\n=== (S4e) dense clusters (>=8 pts): ", [(len(cl), int(N[cl].min()), int(N[cl].max())) for cl in clusters])

def cluster_resid(cov):
    """pooled within-cluster residual of cov after removing logS (both demeaned per cluster)."""
    out = []
    for cl in clusters:
        y = np.log(c[cl]); x = logS[cl]; v = cov[cl]
        A = np.vstack([np.ones_like(x), x]).T
        ry = y - A @ np.linalg.lstsq(A, y, rcond=None)[0]
        rv = v - A @ np.linalg.lstsq(A, v, rcond=None)[0]
        out.append((rv, ry))
    rv = np.concatenate([o[0] for o in out]); ry = np.concatenate([o[1] for o in out])
    return rv, ry

print("  S-controlled within-cluster residual correlations with log c:")
for nm, cov in [("omega", np.array([d["omega"] for d in data], float)),
                ("log maxp", np.log(np.array([d["maxp"] for d in data], float))),
                ("sqfree", np.array([d["sqfree"] for d in data], float)),
                ("logN", logN)]:
    rv, ry = cluster_resid(cov)
    r = float(np.corrcoef(rv, ry)[0, 1])
    RES.setdefault("cluster_partial_all", {})[nm] = r
    print("   %-12s r=%+.3f  (n=%d)" % (nm, r, len(ry)))
# components on the JSONL subset
fullmask = np.array([d["full"] is not None for d in data])
if fullmask.sum() > 30:
    dsub = [d for d in data if d["full"] is not None]
    sub_idx = np.where(fullmask)[0]
    # map sub positions -> global array positions
    csub = np.array([d["c"] for d in dsub])
    Ssub = np.array([d["S"] for d in dsub])
    Nsub = np.array([d["N"] for d in dsub])
    logSsub = np.log(Ssub)
    orderS = np.argsort(Nsub); clS, curS = [], [orderS[0]]
    for i in range(1, len(orderS)):
        if math.log(Nsub[orderS[i]]) - math.log(Nsub[orderS[i - 1]]) > 0.15:
            clS.append(curS); curS = []
        curS.append(orderS[i])
    clS.append(curS); clS = [cl for cl in clS if len(cl) >= 8]
    print("  (JSONL subset clusters:", [(len(cl), int(Nsub[cl].min()), int(Nsub[cl].max())) for cl in clS], ")")
    keys = ["nP", "nD", "nK", "nDK", "trP", "g2max", "g2mean", "g2q999", "ev2"]
    rv_list = {}
    for key in keys:
        v = np.log(np.array([d["full"][key] for d in dsub], float))
        out_r, out_y = [], []
        for cl in clS:
            y = np.log(csub[cl]); x = logSsub[cl]; vv = v[cl]
            A = np.vstack([np.ones_like(x), x]).T
            ry = y - A @ np.linalg.lstsq(A, y, rcond=None)[0]
            rv = vv - A @ np.linalg.lstsq(A, vv, rcond=None)[0]
            out_r.append(rv); out_y.append(ry)
        rr = np.concatenate(out_r); yy = np.concatenate(out_y)
        r = float(np.corrcoef(rr, yy)[0, 1])
        RES.setdefault("cluster_partial_comp", {})[key] = r
        print("   %-8s r=%+.3f (n=%d)" % (key, r, len(yy)))
    # relative component ratios
    for nm, num, den in [("nK/nP", "nK", "nP"), ("nDK/nP", "nDK", "nP"), ("nP/nDK", "nP", "nDK")]:
        v = np.log(np.array([d["full"][num] for d in dsub], float)) - np.log(np.array([d["full"][den] for d in dsub], float))
        out_r, out_y = [], []
        for cl in clS:
            y = np.log(csub[cl]); x = logSsub[cl]; vv = v[cl]
            A = np.vstack([np.ones_like(x), x]).T
            ry = y - A @ np.linalg.lstsq(A, y, rcond=None)[0]
            rv = vv - A @ np.linalg.lstsq(A, vv, rcond=None)[0]
            out_r.append(rv); out_y.append(ry)
        rr = np.concatenate(out_r); yy = np.concatenate(out_y)
        RES.setdefault("cluster_partial_comp", {})[nm] = float(np.corrcoef(rr, yy)[0, 1])
        print("   %-8s r=%+.3f" % (nm, np.corrcoef(rr, yy)[0, 1]))
# smoothness of c in N inside dense clusters: rank corr with logN
rr_list = []
for cl in clusters:
    if len(cl) >= 12 and np.ptp(np.log(N[cl])) > 1e-6:
        rho = stats.spearmanr(N[cl], c[cl]).statistic
        rr_list.append((len(cl), float(rho)))
print("  within-cluster Spearman(c, N):", ["n=%d rho=%+.2f" % x for x in rr_list])
RES["cluster_spearman_c_N"] = rr_list

# residual log-normality after global S-detrend
res_logc = np.log(c) - (ic + bS * logS)
sw = stats.shapiro(res_logc)
RES["res_logc_shapiro"] = [float(sw.statistic), float(sw.pvalue)]
RES["res_logc_std"] = float(res_logc.std(ddof=2))
print("  S-detrended residual: std=%.4f (%.1f%%), Shapiro W=%.4f p=%.2e" %
      (res_logc.std(ddof=2), 100 * res_logc.std(ddof=2), sw.statistic, sw.pvalue))

# ---------------------------------------------------------------- save
def conv(o):
    if isinstance(o, (np.floating,)): return float(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, np.ndarray): return o.tolist()
    raise TypeError(repr(o))
with open(os.path.join(OUT, "stats.json"), "w") as f:
    json.dump(RES, f, indent=1, default=conv)
print("\nsaved s3/out/stats.json")
