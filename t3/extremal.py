"""t3/extremal.py -- Extreme-value theory for cbar = ||T_N||/delta_N (task-70).

Data: 295-row scan (h2/c) dedup -> 288 independent N; 2p controlled family n=145.
(1) decade-bin maxima vs lognormal EV predictions (design-consistent + 2p);
(2) selection-bias-corrected test of N=90014 (max of the screened sample);
(3) tail/heavy-tail diagnostics (GPD, block maxima, Student-t vs normal on log scale);
(4) predicted sup cbar for N<=1e6,1e7,1e8 (expected value + quantiles);
(5) comparison with Theta(eta_N): h=loglogN and general h=alpha*h_max; where (S) is
    tightest, growth-rate comparison, failure probability by N range.
Outputs: t3/out/extremal.json + console tables.
"""
import os, sys, json, math
import numpy as np
from scipy import stats, optimize

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "t3", "out")
os.makedirs(OUT, exist_ok=True)
rng = np.random.default_rng(20261127)
RES = {}
C2 = 0.6601618158468696
S2P = 2 * C2   # 2*C2 = minimum singular series (attained by N=2p)

# ---------------------------------------------------------------- load + de-dup (same rule as s3)
rows = []
with open(os.path.join(ROOT, "h2/c/data/combined.csv")) as f:
    hdr = f.readline().strip().split(",")
    for line in f:
        rows.append(dict(zip(hdr, line.strip().split(","))))
data = [dict(N=float(r["N"]), c=float(r["c"]), S=float(r["S"]),
             dt=float(r["dt"]), omega=int(float(r["omega"])),
             sqfree=int(float(r["sqfree"])), maxp=float(r["maxp"])) for r in rows]
jrec = {}
for fn in ["scan_S1.jsonl", "scan_S2.jsonl", "scan_S3.jsonl", "scan_S4.jsonl"]:
    for line in open(os.path.join(ROOT, "h2/c/data", fn)):
        rr = json.loads(line); jrec[int(rr["N"])] = rr
for d in data:
    d["full"] = jrec.get(int(d["N"]))
by_N = {}
for d in data:
    n = int(d["N"])
    if n not in by_N or d["dt"] < by_N[n]["dt"]:
        by_N[n] = d
data = [by_N[n] for n in sorted(by_N)]
N = np.array([d["N"] for d in data]); c = np.array([d["c"] for d in data])
S = np.array([d["S"] for d in data]); dt = np.array([d["dt"] for d in data])
logN = np.log(N); logS = np.log(S); ng = len(c)
two_p = np.array([abs(s - S2P) < 1.5e-3 and om == 2 for s, om in zip(S, [d["omega"] for d in data])])
m2 = two_p
i90014 = int(np.where(N == 90014)[0][0])
c_obs = float(c.max()); N_obs = int(N[c.argmax()])
print("n=%d  n_2p=%d  Nrange=[%.0f,%.0f]  cmax=%.6f@N=%d  (90014 c=%.6f)" %
      (ng, m2.sum(), N.min(), N.max(), c_obs, N_obs, c[i90014]))
RES["data"] = dict(n=int(ng), n2p=int(m2.sum()), Nmin=float(N.min()), Nmax=float(N.max()),
                   cmax=float(c_obs), Nmax_c=N_obs, c90014=float(c[i90014]),
                   raw=[(int(N[i]), float(c[i]), float(S[i]), float(dt[i])) for i in np.argsort(N)])
print("all: mean=%.4f std=%.4f median=%.4f  logmean=%.4f logstd=%.4f" %
      (c.mean(), c.std(ddof=1), np.median(c), np.log(c).mean(), np.log(c).std(ddof=1)))
print("2p : mean=%.4f median=%.4f logmean=%.4f logstd=%.4f  max=%.4f" %
      (c[m2].mean(), np.median(c[m2]), np.log(c[m2]).mean(), np.log(c[m2]).std(ddof=1), c[m2].max()))
print("top-8 overall:", [(int(N[i]), round(float(c[i]), 4), round(float(S[i]), 3)) for i in np.argsort(c)[::-1][:8]])
print("N in [2.0e4,3.0e4] (S, c):", [(int(N[i]), round(float(S[i]),4), round(float(c[i]),4))
      for i in np.argsort(N) if 2.0e4 <= N[i] <= 3.0e4])

# ---------------------------------------------------------------- models
sl, ic, r, pv, se = stats.linregress(logS, np.log(c))
bS, aS = float(sl), float(ic)
resS = np.log(c) - (aS + bS * logS)
sig_res = float(resS.std(ddof=2))
mu2p, sd2p = float(np.log(c[m2]).mean()), float(np.log(c[m2]).std(ddof=1))
keepL = (N != 90014); keepL2 = (N != 90014) & (N != 90026)
sL, iL, _, pL, seL = stats.linregress(logS[keepL], np.log(c[keepL]))
resL = np.log(c[keepL]) - (iL + sL * logS[keepL]); sig_resL = float(resL.std(ddof=2))
sL2, iL2, _, pL2, seL2 = stats.linregress(logS[keepL2], np.log(c[keepL2]))
resL2 = np.log(c[keepL2]) - (iL2 + sL2 * logS[keepL2]); sig_resL2 = float(resL2.std(ddof=2))
muL = float(np.log(c[m2 & keepL]).mean()); sdL = float(np.log(c[m2 & keepL]).std(ddof=1))
muL2 = float(np.log(c[m2 & keepL2]).mean()); sdL2 = float(np.log(c[m2 & keepL2]).std(ddof=1))
# bootstrap CI for 2p sigma (to carry the uncertainty into the predictions)
bs_sig = []
for _ in range(4000):
    idx = rng.integers(0, int(m2.sum()), int(m2.sum()))
    bs_sig.append(np.log(c[m2][idx]).std(ddof=1))
bs_sig = np.array(bs_sig)
RES["models"] = dict(
    reg_all=dict(a=aS, b=bS, b_se=float(se), sigma_res=sig_res, p=float(pv), r=float(r)),
    reg_LOO=dict(a=float(iL), b=float(sL), sigma_res=sig_resL),
    reg_LOO2=dict(a=float(iL2), b=float(sL2), sigma_res=sig_resL2),
    lognorm_2p=dict(mu=mu2p, sigma=sd2p, n=int(m2.sum()),
                    sigma_CI95=[float(np.quantile(bs_sig, .025)), float(np.quantile(bs_sig, .975))]),
    lognorm_2p_LOO=dict(mu=muL, sigma=sdL), lognorm_2p_LOO2=dict(mu=muL2, sigma=sdL2))
print("\nMODELS")
print("  M_A  log c = %.4f %+.4f logS + N(0,%.4f^2)  (b pm %.4f)" % (aS, bS, sig_res, se))
print("  M_A* (LOO-90014) = %.4f %+.4f logS + N(0,%.4f^2)" % (iL, sL, sig_resL))
print("  M_2p  mu=%.4f sigma=%.4f (CI %.3f-%.3f) | LOO: %.4f,%.4f | LOO2: %.4f,%.4f"
      % (mu2p, sd2p, np.quantile(bs_sig, .025), np.quantile(bs_sig, .975), muL, sdL, muL2, sdL2))

# ---------------------------------------------------------------- exact E[max], quantiles for lognormal
def lognorm_max_E(mu, sigma, n):
    z = np.linspace(-40, 15, 40000)
    vals = (1.0 - stats.norm.cdf(z) ** n) * sigma * np.exp(mu + sigma * z)
    return float(np.trapezoid(vals, z))
def lognorm_max_q(mu, sigma, n, q):
    return float(np.exp(mu + sigma * stats.norm.ppf(q ** (1.0 / n))))
for n in (10, 145, 1000):
    E = lognorm_max_E(mu2p, sd2p, n)
    mc = np.exp(mu2p + sd2p * rng.normal(0, 1, size=(20000, n)).max(axis=1)).mean()
    print("  E[max] check n=%4d exact=%.4f MC=%.4f" % (n, E, mc))

# ---------------------------------------------------------------- (1) binning
def bin_analysis(edges, nsim=20000):
    rows_out = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        sel = (N >= lo) & (N < hi); sel2 = sel & m2
        nb = int(sel.sum()); nb2 = int(sel2.sum())
        if nb < 3: continue
        mx = float(c[sel].max()); Nmx = int(N[sel][c[sel].argmax()])
        sims = aS + bS * logS[sel][None, :] + rng.normal(0, sig_res, size=(nsim, nb))
        mxs = np.exp(sims.max(axis=1)); EA = float(mxs.mean())
        qA = np.quantile(mxs, [0.05, 0.5, 0.95]); pA = float((mxs >= mx).mean())
        E2 = lognorm_max_E(mu2p, sd2p, nb2) if nb2 else float("nan")
        q2 = [lognorm_max_q(mu2p, sd2p, nb2, q) for q in (0.05, 0.5, 0.95)] if nb2 else [float("nan")]*3
        p2 = float(1 - stats.norm.cdf((math.log(mx) - mu2p) / sd2p) ** nb2) if nb2 else float("nan")
        rows_out.append(dict(lo=lo, hi=hi, n=nb, n2p=nb2, max=mx, Nmax=Nmx, mean=float(c[sel].mean()),
                             design_null=dict(E=EA, q05=float(qA[0]), q50=float(qA[1]), q95=float(qA[2]), p_ge_max=pA),
                             model_2p=dict(E=E2, q05=q2[0], q50=q2[1], q95=q2[2], p_ge_max=p2)))
        print("  [%7.0f,%8.0f) n=%3d(n2p=%3d) max=%.4f@%6d | design-null E=%.3f q50=%.3f q95=%.3f p(>=max)=%.3f | 2p E=%.3f p=%.4f"
              % (lo, hi, nb, nb2, mx, Nmx, EA, qA[1], qA[2], pA, E2, p2))
    return rows_out
print("\n=== (1a) DECADE BINS ===")
RES["bins_decade"] = bin_analysis([2.9e3, 1e4, 1e5, 7.1e5])
print("\n=== (1b) FINE LOG BINS ===")
RES["bins_fine"] = bin_analysis([2.9e3, 4e3, 6e3, 1e4, 2e4, 4e4, 8e4, 2e5, 7.1e5])
print("\n=== (1c) 2p-ONLY LOG BINS ===")
edges2p = [2.9e3, 5e3, 8e3, 1.2e4, 2e4, 4e4, 8e4, 2e5, 7.1e5]
rows2 = []
for lo, hi in zip(edges2p[:-1], edges2p[1:]):
    sel = m2 & (N >= lo) & (N < hi); nb = int(sel.sum())
    if nb < 3: continue
    mx = float(c[sel].max()); Nmx = int(N[sel][c[sel].argmax()])
    E = lognorm_max_E(mu2p, sd2p, nb)
    p = float(1 - stats.norm.cdf((math.log(mx) - mu2p) / sd2p) ** nb)
    rows2.append(dict(lo=lo, hi=hi, n=nb, max=mx, Nmax=Nmx, E=E, p_ge_max=p))
    print("  [%7.0f,%7.0f) n2p=%3d max=%.4f@%6d  E=%.3f  p(>=max)=%.3f" % (lo, hi, nb, mx, Nmx, E, p))
RES["bins_2p"] = rows2

# ---------------------------------------------------------------- (2) selection-bias-corrected test of 90014
print("\n=== (2) N=90014 tests (observed c=%.6f) ===" % c[i90014])
lnobs = math.log(c[i90014])
za = (lnobs - muL) / sdL
pa_single = float(1 - stats.norm.cdf(za))
pb_max2p = float(1 - stats.norm.cdf(za) ** int(m2.sum()))
nsim = 40000
sims = iL + sL * logS[None, :] + rng.normal(0, sig_resL, size=(nsim, ng))
mxs = np.exp(sims.max(axis=1))
pc_design = float((mxs >= c[i90014]).mean())
mu_m, sd_m = float(np.log(c).mean()), float(np.log(c).std(ddof=1))
pd_iid = float(1 - stats.norm.cdf((lnobs - mu_m) / sd_m) ** ng)
z_all = (np.log(c[m2]) - muL) / sdL
zs = np.sort(z_all)[::-1]
gap_obs = float(zs[0] - zs[1])
gap_sim = np.sort(rng.normal(0, 1, size=(nsim, int(m2.sum()))), axis=1)[:, ::-1]
gaps = gap_sim[:, 0] - gap_sim[:, 1]
p_gap = float((gaps >= gap_obs).mean())
print("  (a) single random 2p draw, LOO fit:        z=%.3f  p=%.2e" % (za, pa_single))
print("  (b) max of n_2p=%d under LOO 2p model:     p(max>=obs)=%.4f" % (m2.sum(), pb_max2p))
print("  (c) max of the 288-point design (M_A*):    E=%.4f q50=%.4f q95=%.4f  p=%.4f"
      % (mxs.mean(), np.median(mxs), np.quantile(mxs, 0.95), pc_design))
print("  (d) iid marginal population (NOT the right null here): p=%.3f" % pd_iid)
print("  (e) 2p top-gap (z1-z2): obs=%.3f null mean=%.3f  p(gap>=obs)=%.4f" % (gap_obs, gaps.mean(), p_gap))
print("  (f) 2p second-highest z=%.3f ; expected E[max z]~%.2f (median) / %.2f (mean)"
      % (zs[1], stats.norm.ppf(0.5 ** (1.0 / m2.sum())),
         float(np.mean(np.sort(rng.normal(0, 1, size=(20000, int(m2.sum()))), axis=1)[:, -1]))))
RES["test_90014"] = dict(c=float(c[i90014]), z_single=float(za), p_single=pa_single,
                         p_max_2p=pb_max2p, design_E=float(mxs.mean()),
                         design_q50=float(np.median(mxs)), design_q95=float(np.quantile(mxs, 0.95)),
                         p_design=pc_design, p_iid_marginal=pd_iid, gap_obs=gap_obs,
                         gap_mean=float(gaps.mean()), p_gap=p_gap, z2=float(zs[1]))

# ---------------------------------------------------------------- (3) heavy-tail diagnostics
print("\n=== (3) heavy-tail / GPD diagnostics ===")
def gpd_fit(y, label):
    """MLE of GPD on exceedances y=x-u>0; profile-likelihood CI for xi."""
    y = np.asarray(y, float); n = len(y); ybar = y.mean()
    def nll_given_xb(xi, bb):
        if abs(xi) < 1e-9:
            return n * math.log(bb) + np.sum(y / bb)
        if np.any(1 + xi * y / bb <= 0): return 1e9
        return n * math.log(bb) + (1 + 1 / xi) * np.sum(np.log1p(xi * y / bb))
    xis = np.linspace(-0.5, 0.5, 201)
    prof = []
    for xi in xis:
        # beta bounds: support requires bb >= -xi*max(y) if xi<0
        lo = max(1e-6, -xi * y.max() * (1 + 1e-9)) if xi < 0 else 1e-6
        hi = 20.0 * max(ybar, 1e-3)
        if lo >= hi: prof.append((xi, 1e9, np.nan)); continue
        try:
            r = optimize.minimize_scalar(lambda bb: nll_given_xb(xi, bb), bounds=(lo, hi), method="bounded",
                                         options=dict(xatol=1e-10))
            prof.append((xi, float(r.fun), float(r.x)))
        except Exception:
            prof.append((xi, 1e9, np.nan))
    prof = np.array(prof)
    k = int(np.argmin(prof[:, 1])); xi_hat, bb_hat = float(prof[k, 0]), float(prof[k, 2])
    ok = prof[:, 1] <= prof[k, 1] + 1.92
    xi_lo = float(prof[ok, 0].min()); xi_hi = float(prof[ok, 0].max())
    # LR test for xi=0: maximize over beta at xi=0
    r0 = optimize.minimize_scalar(lambda bb: nll_given_xb(0.0, bb), bounds=(1e-6, 20 * max(ybar, 1e-3)),
                                  method="bounded", options=dict(xatol=1e-10))
    LR = 2 * (float(r0.fun) - prof[k, 1])
    print("  %-24s n_u=%3d  xi_hat=%+.3f  beta=%.3f  95%%CI(xi)=[%+.3f,%+.3f]  LR(xi=0)=%.2f"
          % (label, n, xi_hat, bb_hat, xi_lo, xi_hi, LR))
    return dict(n_u=int(n), xi_hat=xi_hat, beta=bb_hat, xi_ci=[xi_lo, xi_hi], LR_xi0=float(LR))
zres = (np.log(c) - (aS + bS * logS)) / sig_res
g1 = gpd_fit(zres[zres > 1.2] - 1.2, "z-resid (all, u=1.2)")
g1b = gpd_fit(zres[zres > 1.0] - 1.0, "z-resid (all, u=1.0)")
ly2 = np.log(c[m2])
u2 = float(np.quantile(ly2, 0.85)); g2 = gpd_fit(ly2[ly2 > u2] - u2, "2p log c (u=q85)")
u2b = float(np.quantile(ly2, 0.90)); g2b = gpd_fit(ly2[ly2 > u2b] - u2b, "2p log c (u=q90)")
# normal vs Student-t on log c (2p): AIC
def fit_t(y):
    def nll(par):
        nu_, mu_, sg_ = par
        if nu_ <= 0.1 or sg_ <= 0: return 1e10
        return -np.sum(stats.t.logpdf(y, nu_, mu_, sg_))
    best = None
    for nu0 in (3, 5, 8, 15, 30):
        r = optimize.minimize(nll, [nu0, y.mean(), y.std()], method="Nelder-Mead",
                              options=dict(xatol=1e-7, fatol=1e-9, maxiter=40000))
        if best is None or r.fun < best.fun: best = r
    return best.x
tpar = fit_t(ly2)
nll_n = -np.sum(stats.norm.logpdf(ly2, mu2p, sd2p)); nll_t = -np.sum(stats.t.logpdf(ly2, *tpar))
aic_n = 2 * nll_n + 4; aic_t = 2 * nll_t + 6
print("  lognormal(2p): AIC=%.2f | Student-t(log): nu=%.2f mu=%.3f s=%.3f AIC=%.2f  dAIC=%+.2f"
      % (aic_n, tpar[0], tpar[1], tpar[2], aic_t, aic_t - aic_n))
print("  LR(normal vs t on log scale)=%.2f" % (2 * (nll_n - nll_t)))
RES["tail"] = dict(gpd=dict(z_u12=g1, z_u10=g1b, log2p_q85=g2, log2p_q90=g2b),
                   t_fit=dict(nu=float(tpar[0]), mu=float(tpar[1]), s=float(tpar[2]),
                              aic=float(aic_t)), norm_fit=dict(aic=float(aic_n)),
                   LR_normal_vs_t=float(2 * (nll_n - nll_t)))
# block maxima test (2p sample split into 8 blocks along N)
def block_max_test(k=8):
    order = np.argsort(N[m2]); y = np.log(c[m2])[order]; n = len(y)
    blocks = np.array_split(np.arange(n), k)
    zmax_obs = np.array([(y[b].max() - muL) / sdL for b in blocks])
    nb = len(blocks[0])
    # theoretical quantiles of max-of-nb standard normal at plotting positions i/(k+1)
    probs = (np.arange(1, k + 1) - 0.5) / k
    zq = stats.norm.ppf(probs ** (1.0 / nb))
    return dict(k=k, nb=int(nb), zmax_obs=[float(v) for v in zmax_obs], z_theory=[float(v) for v in zq],
                corr=float(np.corrcoef(zmax_obs, zq)[0, 1]))
bm = block_max_test(8)
print("  block maxima (8 blocks, n_b=%d): corr(obs zmax, Gumbel theory)=%.3f" % (bm["nb"], bm["corr"]))
print("    obs  ", " ".join("%.2f" % v for v in bm["zmax_obs"]))
print("    theory", " ".join("%.2f" % v for v in bm["z_theory"]))
RES["block_max"] = bm
# GPD-based predicted max quantiles (2p log scale above u2b)
def gpd_max_quantiles(xi, beta, u, n, n_u, qs):
    out = []
    for q in qs:
        lhs = (n / n_u) * (1 - q ** (1.0 / n))
        t = (beta / xi) * (lhs ** (-xi) - 1) if abs(xi) > 1e-6 else -beta * math.log(lhs)
        out.append(u + t)
    return out
xi2, be2 = g2b["xi_hat"], g2b["beta"]
pred_gpd = {}
for n in (145, 41538, 348513, 2850000):
    pred_gpd[str(n)] = [float(math.exp(v)) for v in gpd_max_quantiles(xi2, be2, u2b, n, g2b["n_u"], (0.05, 0.5, 0.95))]
print("  GPD tail (2p log c, xi=%+.3f): max c at n=145 %s ; n=2.85e6 %s"
      % (xi2, ["%.2f" % v for v in pred_gpd["145"]], ["%.2f" % v for v in pred_gpd["2850000"]]))
RES["pred_gpd_tail"] = dict(xi=float(xi2), beta=float(be2), u=float(u2b), n_u=int(g2b["n_u"]), pred=pred_gpd)

# ---------------------------------------------------------------- (4) prediction of sup cbar
def prime_count(n):
    if n < 2: return 0
    bs = np.ones(n + 1, dtype=bool); bs[0:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if bs[p]: bs[p*p::p] = False
    return int(bs.sum())
np2 = {X: prime_count(X // 2) for X in (10**6, 10**7, 10**8)}
print("\n=== (4) predicted sup cbar for N <= X (2p worst family, n=pi(X/2)) ===")
print("  X         n_2p        E[max]   5%      50%     95%   | full-fit E | sigma+CI E")
pred = {}
for X, n in np2.items():
    E = lognorm_max_E(muL, sdL, n)
    qq = [lognorm_max_q(muL, sdL, n, q) for q in (0.05, 0.5, 0.95)]
    Ef = lognorm_max_E(mu2p, sd2p, n)
    Ehi = lognorm_max_E(muL, sdL * (np.quantile(bs_sig, .975) / sd2p), n)
    pred[str(X)] = dict(n2p=int(n), E=float(E), q05=float(qq[0]), q50=float(qq[1]), q95=float(qq[2]),
                        E_full=float(Ef), E_sigma_hi=float(Ehi))
    print("  %9.0e %10d  %.3f  %.3f  %.3f  %.3f  |  %.3f  |  %.3f" % (X, n, E, qq[0], qq[1], qq[2], Ef, Ehi))
# scan-design replication (n=288 points with the empirical S mixture)
sims = aS + bS * logS[None, :] + rng.normal(0, sig_res, size=(nsim, ng))
mxs = np.exp(sims.max(axis=1))
print("  scan-design n=%d: E[max]=%.3f q05=%.3f q50=%.3f q95=%.3f"
      % (ng, mxs.mean(), *np.quantile(mxs, [0.05, 0.5, 0.95])))
RES["pred_sup"] = dict(per_X=pred, scan_design=dict(n=int(ng), E=float(mxs.mean()),
                      q05=float(np.quantile(mxs, .05)), q50=float(np.median(mxs)),
                      q95=float(np.quantile(mxs, .95))))
# all-even-N check at X=1e6: compute S(N) for every even N<=1e6, test 2p dominance of the max
def S_of_even(Nmax):
    m = Nmax // 2
    mval = np.arange(1, m + 1)            # N=2*mval
    logS = np.full(len(mval), math.log(S2P))
    sieve = np.ones(m + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(m ** 0.5) + 1):
        if sieve[i]: sieve[i*i::i] = False
    primes = np.nonzero(sieve)[0]
    for q in primes:
        if q == 2: continue
        pos = np.arange(q - 1, m, q)      # positions j where mval[j]=j+1 divisible by q
        logS[pos] += math.log((q - 1.0) / (q - 2.0))
    return 2 * mval, np.exp(logS)
NN1e6, S1e6 = S_of_even(10**6)
ND = 400
sims2 = aS + bS * np.log(S1e6)[None, :] + rng.normal(0, sig_res, size=(ND, len(NN1e6)))
mxs2 = np.exp(sims2.max(axis=1)); arg = np.argmax(sims2, axis=1)
frac_2p = float(np.mean([abs(S1e6[a] - S2P) < 1e-3 for a in arg]))
print("  all-even-N <=1e6: n=%d  S range [%.3f,%.3f] | simulated max E=%.3f q50=%.3f q95=%.3f | argmax 2p-like %.1f%%"
      % (len(NN1e6), S1e6.min(), S1e6.max(), mxs2.mean(), np.median(mxs2), np.quantile(mxs2, .95), 100 * frac_2p))
print("  observed max with N<=1e6: c=%.4f @N=%d" % (c[N <= 10**6].max(), N[N <= 10**6][c[N <= 10**6].argmax()]))
RES["all_even_1e6"] = dict(n=int(len(NN1e6)), E=float(mxs2.mean()), q50=float(np.median(mxs2)),
                           q95=float(np.quantile(mxs2, .95)), frac_argmax_2p=frac_2p,
                           c_obs=float(c[N <= 10**6].max()), N_obs=int(N[N <= 10**6][c[N <= 10**6].argmax()]))

# ---------------------------------------------------------------- (5) Theta(eta) comparison
print("\n=== (5) (S) threshold Theta(eta_N) vs sup cbar ===")
def hmax(Nv, Sv):
    return 0.5 * np.sqrt(Nv * Sv / np.log(Nv) ** 3)   # eta=1/4 boundary
h_ll = np.log(np.log(N))
eta_ll = h_ll ** 2 * logN ** 3 / (N * S)
Theta_ll = 1.0 / (2.0 * np.sqrt(np.minimum(eta_ll, .25) * (1 - np.minimum(eta_ll, .25))))
rho = c / Theta_ll
feas = eta_ll <= 0.25
print("  h=loglogN: admissible (eta<=1/4) n=%d/%d ; on admissible: Theta in [%.4f,%.4f]"
      % (feas.sum(), ng, Theta_ll[feas].min(), Theta_ll[feas].max()))
print("  worst rho on admissible: %.4f @N=%d (c=%.4f, Theta=%.4f)"
      % (rho[feas].max(), N[feas][rho[feas].argmax()], c[feas][rho[feas].argmax()], Theta_ll[feas][rho[feas].argmax()]))
fails = np.where(feas & (c > Theta_ll))[0]
print("  observed finite-N failures (h=loglogN): n=%d ->" % len(fails),
      [(int(N[i]), round(float(c[i]), 4), round(float(Theta_ll[i]), 4)) for i in fails])
print("  (also: any N with N>e^10 failing?  ",
      [(int(N[i]), round(float(c[i]), 4)) for i in fails if N[i] > 22026.4658])
RES["theta_ll"] = dict(feas_n=int(feas.sum()), Theta_feas_min=float(Theta_ll[feas].min()),
                       Theta_feas_max=float(Theta_ll[feas].max()), worst_rho=float(rho[feas].max()),
                       N_worst=int(N[feas][rho[feas].argmax()]),
                       failures=[(int(N[i]), float(c[i]), float(Theta_ll[i])) for i in fails],
                       curve=[(int(N[i]), float(Theta_ll[i]), float(rho[i]), bool(feas[i])) for i in np.argsort(N)])
def N0_solve(hfun, Sval, lo=3e3, hi=1e9):
    f = lambda lx: hfun(math.exp(lx)) ** 2 * lx ** 3 / (math.exp(lx) * Sval) - 0.25
    try: return math.exp(optimize.brentq(f, math.log(lo), math.log(hi), maxiter=200))
    except Exception: return float("nan")
N0 = N0_solve(lambda n: math.log(max(math.log(n), 1.0001)), S2P)
def Theta_of_N(Nv, hfun, Sval=S2P):
    hv = hfun(Nv); lv = math.log(Nv)
    et = min(hv ** 2 * lv ** 3 / (Nv * Sval), 0.25)
    return 1.0 / (2 * math.sqrt(et * (1 - et)))
print("  h=loglogN: N0 (eta=1/4, S=S2P) = %.1f ; Theta(N0)=%.4f ; Theta(e^10)=%.4f"
      % (N0, 2 / math.sqrt(3), Theta_of_N(22026.4658, lambda n: math.log(math.log(n)))))
def p_fail(Nv, mu, sd, alpha=None):
    if alpha is None:
        hv = np.log(np.log(np.maximum(Nv, math.e)))
        et = hv ** 2 * np.log(Nv) ** 3 / (Nv * S2P)
        Th = 1.0 / (2.0 * np.sqrt(np.minimum(et, .25) * (1 - np.minimum(et, .25))))
    else:
        Th = 1.0 / (alpha * np.sqrt(1.0 - alpha ** 2 / 4.0))
    return 1 - stats.norm.cdf((np.log(Th) - mu) / sd), Th
print("\n  per-point failure prob p(N) at selected N (2p LOO model, h=loglogN):")
for nv in (1.4e4, 1.6e4, 2e4, 22026.5, 3e4, 5e4, 1e5, 2e5, 5e5, 1e6, 1e7, 1e8):
    pv_, th = p_fail(np.array([nv]), muL, sdL)
    print("    N=%9.5g  Theta=%.3f  p_fail=%.4f" % (nv, float(th[0]), float(pv_[0])))
def expected_failures(N1, N2, mu, sd, alpha=None, ngrid=4000):
    lx = np.linspace(math.log(N1), math.log(N2), ngrid); nv = np.exp(lx)
    pv, _ = p_fail(nv, mu, sd, alpha)
    dens = 1.0 / (2.0 * np.log(nv / 2.0))     # density of 2p N's
    return float(np.trapezoid(pv * dens * nv, lx))
ef = expected_failures(N0 * 1.0001, 1e8, muL, sdL)
print("  expected # failing 2p N in [N0,1e8] (h=loglogN) = %.1f" % ef)
cum = [(X, expected_failures(N0 * 1.0001, X, muL, sdL)) for X in (2e4, 3e4, 5e4, 1e5, 2e5, 1e6, 1e7, 1e8)]
print("  expected failures in [N0,X]:", [(("%.0e" % X), round(v, 2)) for X, v in cum])
def solve_Nsafe(thr):
    def f(lx): return expected_failures(math.exp(lx), 1e8, muL, sdL) - thr
    return math.exp(optimize.brentq(f, math.log(N0 * 1.0001), math.log(1e8), maxiter=300))
Nsafe05 = solve_Nsafe(0.05); Nsafe50 = solve_Nsafe(0.5)
print("  N_safe: E[#future failures]<=0.05 at N=%.3g ; <=0.5 at N=%.3g" % (Nsafe05, Nsafe50))
# also within the paper's own domain N>e^10
ef_dom = expected_failures(22026.4658, 1e8, muL, sdL)
print("  expected # failures inside paper domain [e^10,1e8] = %.1f" % ef_dom)
RES["risk_ll"] = dict(N0=float(N0), expected_failures_total=ef, expected_failures_domain=ef_dom,
                      cum=[(float(X), float(v)) for X, v in cum],
                      Nsafe_05=float(Nsafe05), Nsafe_50=float(Nsafe50),
                      p_per_point=[(float(nv), float(p_fail(np.array([nv]), muL, sdL)[0][0]))
                                   for nv in (1.4e4, 1.6e4, 2e4, 22026.5, 3e4, 5e4, 1e5, 2e5, 5e5, 1e6, 1e7, 1e8)])
# general h family: floor Theta and critical alpha
print("\n  general h=alpha*h_max: Theta=1/(alpha sqrt(1-alpha^2/4)), floor Theta(eta=1/4)=2/sqrt3=%.4f" % (2 / math.sqrt(3)))
frac_floor = float((c > 2 / math.sqrt(3)).mean()); frac_floor2p = float((c[m2] > 2 / math.sqrt(3)).mean())
print("  P(c > 2/sqrt3): all=%.3f  2p=%.3f  (=> strongest admissible (S) numerically false)" % (frac_floor, frac_floor2p))
crit = {}
for X in (10**6, 10**7, 10**8):
    n = np2[X]
    a = math.exp(-muL - sdL * math.sqrt(2 * math.log(n)))
    crit[str(X)] = dict(alpha_crit=float(a), n2p=int(n))
    print("  X=%9.0e n_2p=%8d  alpha_crit=exp(-mu-sigma*sqrt(2 ln n))=%.3f" % (X, n, a))
alpha_h = h_ll / hmax(N, S)
eta_need = 0.5 * (1 - np.sqrt(np.maximum(1 - 1.0 / c ** 2, 0)))
alpha_need = np.sqrt(4 * eta_need)
print("  for h=loglogN: alpha_h=h/h_max in [%.2e,%.2e] (max at N=%d); median alpha_need=%.3f"
      % (alpha_h.min(), alpha_h.max(), N[alpha_h.argmax()], np.median(alpha_need)))
print("  margin ratio alpha_need/alpha_h at admissible points: median=%.2e (>=1 means (S) holds)"
      % np.median((alpha_need / alpha_h)[feas]))
RES["general_h"] = dict(Theta_floor=float(2 / math.sqrt(3)), frac_gt_floor_all=frac_floor,
                        frac_gt_floor_2p=frac_floor2p, alpha_crit=crit,
                        alpha_h_range=[float(alpha_h.min()), float(alpha_h.max())],
                        N_alpha_h_max=int(N[alpha_h.argmax()]),
                        alpha_need_over_alpha_h_median_feas=float(np.median((alpha_need / alpha_h)[feas])))
lx = np.log(N[feas]); lTh = np.log(Theta_ll[feas])
sll = stats.linregress(lx, lTh)
print("\n  empirical d log(Theta_ll)/d logN = %.3f  (theory local ~0.5)" % sll.slope)
RES["growth"] = dict(theta_slope_vs_logN=float(sll.slope),
                     theta_formula="Theta ~ sqrt(N*S)/(2h (logN)^{3/2}), h=loglogN",
                     sup_formula="sup cbar(N<=X) ~ exp(mu+sigma*sqrt(2 ln pi(X/2)))")

# ---------------------------------------------------------------- grid data for figures
grid = np.exp(np.linspace(math.log(2.9e3), math.log(1e9), 500))
hgrid = np.log(np.log(grid)); etag = hgrid ** 2 * np.log(grid) ** 3 / (grid * S2P)
Thg = 1.0 / (2.0 * np.sqrt(np.minimum(etag, .25) * (1 - np.minimum(etag, .25))))
pg, _ = p_fail(grid, muL, sdL)
RES["figure_data"] = dict(grid=[float(v) for v in grid], Theta_ll=[float(v) for v in Thg],
                          eta=[float(v) for v in etag], p_fail=[float(v) for v in pg],
                          hmax=[float(v) for v in hmax(grid, S2P)])
# envelope curves as function of X (sup over N<=X)
env = {}
for X in np.exp(np.linspace(math.log(3e3), math.log(1e8), 120)):
    n = max(1, int(round(X / (2 * math.log(max(X / 2, 3))))))  # pi(X/2) approx for plot
    # use exact only at anchors; approximation fine for the plot curve
    env.setdefault("X", []).append(float(X))
    env.setdefault("E", []).append(float(lognorm_max_E(muL, sdL, n)))
    env.setdefault("q95", []).append(float(lognorm_max_q(muL, sdL, n, 0.95)))
RES["figure_data"]["envelope"] = env
json.dump(RES, open(os.path.join(OUT, "extremal.json"), "w"), indent=1, default=float)
print("\nwrote", os.path.join(OUT, "extremal.json"))
