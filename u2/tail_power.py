"""u2/tail_power.py -- task-72: is the tail index xi of log cbar > 0 (heavy tail) or = 0
(lognormal/Gumbel)?  Tail estimation + threshold sensitivity + profile CI + model comparison
+ POWER ANALYSIS (can the existing data distinguish xi=0 from xi=0.17?) + scenario predictions.

Data: h2/c/data/combined.csv + scan_S*.jsonl (dedup min dt) + u2/data/scan_u2_b*.jsonl (new).
Scale: y = log cbar.  H0 (lognormal): y ~ N(mu,sigma^2) stationary.  H1 (heavy): upper tail of
y is GPD(xi>0,beta) above threshold u.  xi>0  <=>  sup cbar ~ exp(c n^xi) (super-polynomial).
Outputs: u2/out/tail_power.json
"""
import os, sys, json, math, csv
import numpy as np
from scipy import stats, optimize

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "u2", "out")
os.makedirs(OUT, exist_ok=True)
rng = np.random.default_rng(20261127)
C2 = 0.6601618158468696
S2P = 2 * C2
RES = {}
np.set_printoptions(precision=6, suppress=False)

# =============================================================== data loading
def factor_powers(n):
    n = int(n); out = []; d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0: n //= d; e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1: out.append((n, 1))
    return out

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

FAMS = [(2, 2.0), (6, 2.0), (30, 4.0 * 2 / 3 * 3 / 2), (210, None), (2310, None),
        (30030, None), (510510, None)]

def fam_mult(K):
    """S(N)/(2 C2) for N=K*p, p prime > all primes of K."""
    out = 1.0
    for q, e in factor_powers(K):
        if q > 2:
            out *= (q - 1.0) / (q - 2.0)
    return out

def fam_of(N):
    """return K if N=K*p with K in {2,6,30,210,2310,30030} and p prime > max prime(K)."""
    if N % 2: return None
    for K in (2, 6, 30, 210, 2310, 30030, 510510):
        if N % K == 0:
            p = N // K
            if p <= 1 or not is_prime(p): continue
            mp = max(q for q, e in factor_powers(K)) if K > 1 else 1
            if p > mp and (K % 2 == 0) and (N // 2) % 1 == 0:
                return K
    return None

def load_records():
    recs = []
    p = os.path.join(ROOT, "h2", "c", "data", "combined.csv")
    for r in csv.DictReader(open(p)):
        recs.append(dict(N=int(float(r["N"])), c=float(r["c"]), S=float(r["S"]), dt=float(r["dt"]),
                         omega=int(float(r["omega"])), sqfree=int(float(r["sqfree"])),
                         maxp=int(float(r["maxp"])), src="csv"))
    for fn in ("scan_S1.jsonl", "scan_S2.jsonl", "scan_S3.jsonl", "scan_S4.jsonl"):
        p = os.path.join(ROOT, "h2", "c", "data", fn)
        if not os.path.exists(p): continue
        for line in open(p):
            line = line.strip()
            if not line: continue
            r = json.loads(line)
            recs.append(dict(N=int(r["N"]), c=float(r["c"]), S=float(r["S"]), dt=float(r["dt"]),
                             omega=int(r.get("omega", 0)), sqfree=int(r.get("sqfree", 0)),
                             maxp=int(r.get("maxp", 0)), src="jsonl",
                             phi2=r.get("phi2"), secs=r.get("secs"), herm=r.get("herm")))
    n_new = 0
    for fn in ("scan_u2_b3.jsonl", "scan_u2_b4.jsonl", "scan_u2_b1.jsonl", "scan_u2_b2.jsonl"):
        p = os.path.join(ROOT, "u2", "data", fn)
        if not os.path.exists(p): continue
        for line in open(p):
            line = line.strip()
            if not line: continue
            r = json.loads(line)
            if "error" in r: continue
            recs.append(dict(N=int(r["N"]), c=float(r["c"]), S=float(r["S"]), dt=float(r["dt"]),
                             omega=0, sqfree=0, maxp=0, src="u2", phi2=r.get("phi2"),
                             secs=r.get("secs"), herm=r.get("herm")))
            n_new += 1
    # dedup: min dt; on tie prefer csv
    byN = {}
    for r in recs:
        N = r["N"]; prev = byN.get(N)
        if prev is None or r["dt"] < prev["dt"] - 1e-12:
            byN[N] = r
        elif abs(r["dt"] - prev["dt"]) < 1e-12 and prev["src"] != "csv" and r["src"] == "csv":
            byN[N] = r
    data = [byN[n] for n in sorted(byN)]
    return data, n_new

data, n_new = load_records()
N = np.array([d["N"] for d in data], float)
c = np.array([d["c"] for d in data], float)
S = np.array([d["S"] for d in data], float)
dt = np.array([d["dt"] for d in data], float)
src = np.array([d["src"] for d in data])
ng = len(c)
logN = np.log(N); logS = np.log(S); logc = np.log(c)
fam = np.array([fam_of(int(x)) for x in N])
base = src != "u2"
print("data: n=%d (new u2: %d) N=[%.0f,%.0f] dt=%s" %
      (ng, n_new, N.min(), N.max(), {float(v): int((dt == v).sum()) for v in np.unique(dt)}))
FAMLIST = (2, 6, 30, 210, 2310, 30030, 510510)
famcount = {str(k): int(np.sum(fam == k)) for k in FAMLIST if np.any(fam == k)}
print("families:", famcount)
RES["data"] = dict(n=int(ng), n_new=int(n_new), Nmin=float(N.min()), Nmax=float(N.max()),
                   n2p=int((fam == 2).sum()), nbase=int(base.sum()), n_each=famcount)

# =============================================================== base models
sl, ic, rv, pv, se = stats.linregress(logS[base], logc[base])
aA, bA = float(ic), float(sl)
resA = logc - (aA + bA * logS)
sigA = float(resA[base].std(ddof=2))
zA = resA / sigA
m2 = fam == 2
ly2 = logc[m2]
mu2, sd2 = float(ly2.mean()), float(ly2.std(ddof=1))
# LOO versions (drop the two largest base points)
top2 = np.argsort(logc)[::-1][:2]
keep = np.ones(ng, bool); keep[top2] = False
slL, icL, _, _, _ = stats.linregress(logS[keep & base], logc[keep & base])
resL = logc[keep & base] - (icL + slL * logS[keep & base])
sigL = float(resL.std(ddof=2))
m2L = m2 & keep
mu2L, sd2L = float(logc[m2L].mean()), float(logc[m2L].std(ddof=1))
print("M_A   : log c = %.4f %+.4f logS + N(0,%.4f^2)  (b se %.4f, r=%.3f)" % (aA, bA, sigA, se, rv))
print("M_A*  : %.4f %+.4f logS + N(0,%.4f^2)  [drop top2]" % (icL, slL, sigL))
print("M_2p  : mu=%.4f sigma=%.4f (n=%d) | LOO mu=%.4f sigma=%.4f" % (mu2, sd2, m2.sum(), mu2L, sd2L))
RES["models"] = dict(M_A=dict(a=aA, b=bA, b_se=float(se), sigma=sigA, r=float(rv)),
                     M_A_LOO=dict(a=float(icL), b=float(slL), sigma=sigL),
                     M_2p=dict(mu=mu2, sigma=sd2, n=int(m2.sum())),
                     M_2p_LOO=dict(mu=mu2L, sigma=sd2L, n=int(m2L.sum())))

# =============================================================== GPD utilities
def gpd_nll(xi, beta, y):
    n = len(y)
    if not np.isfinite(beta) or beta <= 0: return 1e12
    if abs(xi) < 1e-12:
        return n * math.log(beta) + float(np.sum(y)) / beta
    z = 1.0 + xi * np.asarray(y) / beta
    if np.any(z <= 0): return 1e12
    return n * math.log(beta) + (1.0 + 1.0 / xi) * float(np.sum(np.log(z)))

def gpd_fit(y):
    """MLE of GPD(xi,beta) on positive exceedances y. Returns xi,beta,nll."""
    y = np.asarray(y, float); n = len(y); ybar = float(y.mean())
    def negll(p):
        return gpd_nll(p[0], math.exp(p[1]), y)
    def grad(p):
        xi = p[0]; beta = math.exp(p[1])
        z = 1.0 + xi * y / beta
        if np.any(z <= 0) or abs(xi) < 1e-12:
            return np.array([0.0, 0.0])
        lnz = float(np.sum(np.log(z)))
        gbeta = -n / beta + (1.0 + 1.0 / xi) * float(np.sum(xi * y / beta ** 2 / z))
        gxi = lnz / xi ** 2 - (1.0 + 1.0 / xi) * float(np.sum(y / beta / z))
        # scipy minimizes nll = -loglik, so the jacobian is MINUS the score
        return -np.array([gxi, gbeta * beta])
    best = None
    for x0 in [(0.1, math.log(ybar)), (0.0, math.log(ybar)), (-0.1, math.log(ybar))]:
        try:
            r = optimize.minimize(negll, x0, jac=grad, method="L-BFGS-B",
                                  bounds=[(-0.49, 0.99), (math.log(1e-8), math.log(1e3 * max(ybar, 1e-6)))])
        except Exception:
            continue
        if np.isfinite(r.fun) and (best is None or r.fun < best.fun):
            best = r
    if best is None:
        raise RuntimeError("GPD fit failed")
    return float(best.x[0]), float(math.exp(best.x[1])), float(best.fun)

def gpd_lr0(y):
    """LR test xi=0 (exponential tail) vs xi free; boundary chi^2 mixture p-value."""
    y = np.asarray(y, float); n = len(y); ybar = float(y.mean())
    xi, beta, nll = gpd_fit(y)
    nll0 = n * math.log(ybar) + n
    LR = 2.0 * (nll0 - nll)
    p_asym = 0.5 * stats.chi2.sf(max(LR, 0.0), 1)
    return dict(n_u=int(n), xi=xi, beta=beta, nll=nll, nll0=nll0, LR=float(LR), p_asym=float(p_asym))

def gpd_profile_ci(y, xis=None):
    y = np.asarray(y, float); n = len(y); ybar = float(y.mean())
    if xis is None:
        xis = np.linspace(-0.45, 0.60, 106)
    prof = []
    lb_hi = math.log(max(20 * ybar, 1e-3))
    for xi in xis:
        def negll(lb):
            return gpd_nll(xi, math.exp(lb), y)
        lo = math.log(1e-8)
        bb = (xi * np.max(y)) if xi < 0 else 0.0
        if xi < 0:
            lo = max(lo, math.log(max(-xi * np.max(y) * (1 + 1e-9), 1e-8)))
        if lo >= lb_hi:
            prof.append(1e12); continue
        r = optimize.minimize_scalar(negll, bounds=(lo, lb_hi), method="bounded",
                                     options=dict(xatol=1e-10))
        prof.append(float(r.fun))
    prof = np.array(prof)
    k = int(np.argmin(prof)); xhat = float(xis[k]); nllmin = float(prof[k])
    ok = prof <= nllmin + stats.chi2.ppf(0.95, 1)
    if ok.any():
        ci = [float(xis[ok].min()), float(xis[ok].max())]
        hit_lo = ok[0]; hit_hi = ok[-1]
    else:
        ci = [float(xhat), float(xhat)]; hit_lo = hit_hi = True
    # LR(xi=0): maximize beta at xi=0 == mean
    nll0 = n * math.log(ybar) + n
    return dict(n_u=int(n), xi_hat=xhat, nll_min=nllmin, ci95=ci,
                open_lo=bool(hit_lo), open_hi=bool(hit_hi),
                LR0=float(2 * (nll0 - nllmin)), p0=float(0.5 * stats.chi2.sf(max(2 * (nll0 - nllmin), 0), 1)),
                xis=[float(v) for v in xis], prof=[float(v) for v in prof])

def hill(y, k):
    """Standard Hill estimator on the upper k order statistics of y:
    xi_hat = mean_{i<=k} log(y_(i)) - log(y_(k+1)); requires y_(k+1)>0."""
    ys = np.sort(np.asarray(y, float))[::-1]
    if k + 1 > len(ys): return np.nan
    u = ys[k]
    if u <= 0 or ys[0] <= 0: return np.nan
    return float(np.mean(np.log(ys[:k])) - math.log(u))

def hill_series(y, kmax=None):
    ys = np.sort(np.asarray(y, float))[::-1]
    n = len(ys)
    if kmax is None: kmax = int(n * 0.45)
    ks = []; vals = []
    for k in range(5, kmax + 1):
        u = ys[k]
        if u <= 0 or ys[0] <= 0: break
        ks.append(k); vals.append(float(np.mean(np.log(ys[:k])) - math.log(u)))
    return np.array(ks), np.array(vals)

# =============================================================== tail estimation
def qthr(y, q):
    u = float(np.quantile(y, q))
    return y[y > u] - u

samples = {"z_res_all": zA, "2p_logc": ly2, "2p_z": (ly2 - mu2) / sd2}
# pooled controlled families, standardised within family (n>=5)
zpool = np.full(ng, np.nan)
for K in (2, 6, 30, 210, 2310, 30030):
    mm = fam == K
    if mm.sum() >= 5:
        zpool[mm] = (logc[mm] - logc[mm].mean()) / max(logc[mm].std(ddof=1), 1e-9)
samples["pooled_families_z"] = zpool[np.isfinite(zpool)]
RES["samples"] = {k: dict(n=int(len(v)), mean=float(np.mean(v)), std=float(np.std(v, ddof=1)))
                  for k, v in samples.items()}
print("\n=== samples ===")
for k, v in samples.items():
    print("  %-18s n=%4d mean=%+.4f std=%.4f" % (k, len(v), np.mean(v), np.std(v, ddof=1)))

print("\n=== (1) Hill plot (y = log cbar / standardised) ===")
hill_out = {}
for name, y in samples.items():
    ks, hv = hill_series(y)
    hill_out[name] = dict(k=[int(x) for x in ks], xi=[float(x) for x in hv])
    if len(ks):
        sel = [i for i, k in enumerate(ks) if k in (10, 15, 20, 30, 40, 50)]
        print("  %-18s k(10/20/30/50): %s" % (name, " ".join("%.2f" % hv[i] for i in sel)))
RES["hill"] = hill_out

print("\n=== (2) GPD threshold sensitivity ===")
QS = [0.75, 0.80, 0.85, 0.875, 0.90, 0.925, 0.95, 0.975]
gpd_tab = {}
for name in ("z_res_all", "2p_logc", "pooled_families_z"):
    y = samples[name]
    rows = []
    for q in QS:
        ex = qthr(y, q)
        if len(ex) < 8: continue
        fit = gpd_lr0(ex)
        ci = gpd_profile_ci(ex)
        row = dict(q=q, **{k: fit[k] for k in ("n_u", "xi", "beta", "LR", "p_asym")},
                   ci95=ci["ci95"], open_lo=ci["open_lo"], open_hi=ci["open_hi"])
        rows.append(row)
        print("  %-18s q=%.3f n_u=%3d xi=%+.3f beta=%.3f CI95=[%+.2f,%+.2f] LR=%.2f p=%.3f"
              % (name, q, row["n_u"], row["xi"], row["beta"], row["ci95"][0], row["ci95"][1], row["LR"], row["p_asym"]))
    gpd_tab[name] = rows
RES["gpd_threshold"] = gpd_tab
# primary estimate at q=0.90 for the full residual sample (as in t3)
prim = gpd_profile_ci(samples["z_res_all"][samples["z_res_all"] > np.quantile(samples["z_res_all"], 0.90)] -
                      np.quantile(samples["z_res_all"], 0.90))
RES["primary"] = dict(sample="z_res_all", u=float(np.quantile(samples["z_res_all"], 0.90)),
                      xi=prim["xi_hat"], ci95=prim["ci95"], LR0=prim["LR0"], p0=prim["p0"])

# =============================================================== model comparison
print("\n=== (3) lognormal vs heavy-tail alternatives ===")
def fit_t(y):
    def nll(par):
        nu_, mu_, sg_ = par
        if nu_ <= 0.1 or sg_ <= 0: return 1e10
        return -float(np.sum(stats.t.logpdf(y, nu_, mu_, sg_)))
    best = None
    for nu0 in (3, 5, 8, 15, 30, 60):
        r = optimize.minimize(nll, [nu0, np.mean(y), np.std(y)], method="Nelder-Mead",
                              options=dict(xatol=1e-7, fatol=1e-10, maxiter=40000))
        if best is None or r.fun < best.fun: best = r
    return float(best.x[0]), float(best.x[1]), float(best.x[2]), float(best.fun)

def norm_nll(y):
    mu, sg = float(np.mean(y)), float(np.std(y))
    return mu, sg, float(-np.sum(stats.norm.logpdf(y, mu, sg)))

def vuong(ll1, ll2, k1, k2, label=""):
    d = np.asarray(ll1) - np.asarray(ll2); n = len(d)
    m = float(d.mean()); s = float(d.std(ddof=1))
    if s <= 0: return dict(z=float("nan"), p=1.0)
    z = m / (s / math.sqrt(n))
    z_aic = (m - (k1 - k2) / n) / (s / math.sqrt(n))
    p = float(2 * (1 - stats.norm.cdf(abs(z))))
    return dict(z=float(z), p=float(p), z_aic=float(z_aic),
                p_aic=float(2 * (1 - stats.norm.cdf(abs(z_aic)))), n=int(n))

def spliced_logpdf(y, mu, sigma, xi, beta, u):
    """normal body for y<=u, GPD tail for y>u, tail weight w=1-Phi((u-mu)/sigma)."""
    from scipy.stats import genpareto
    w = float(stats.norm.sf((u - mu) / sigma))
    ll = np.empty(len(y))
    bod = y <= u
    ll[bod] = stats.norm.logpdf(y[bod], mu, sigma)
    ll[~bod] = math.log(w) + genpareto.logpdf(y[~bod] - u, c=xi, scale=beta)
    return ll

def fit_spliced(y):
    """MLE of spliced normal+GPD model, u = empirical q90 fixed."""
    u = float(np.quantile(y, 0.90))
    def nll(p):
        mu, ls, xi, lbeta = p
        sg = math.exp(ls); be = math.exp(lbeta)
        if sg <= 1e-6 or be <= 1e-6 or xi <= -0.49 or xi > 0.99: return 1e10
        ll = spliced_logpdf(y, mu, sg, xi, be, u)
        if not np.all(np.isfinite(ll)): return 1e10
        return -float(np.sum(ll))
    best = None
    for x0 in [(np.mean(y), math.log(np.std(y)), 0.1, math.log(0.5 * np.std(y))),
               (np.mean(y), math.log(np.std(y)), 0.0, math.log(0.5 * np.std(y)))]:
        r = optimize.minimize(nll, x0, method="Nelder-Mead",
                              options=dict(xatol=1e-8, fatol=1e-10, maxiter=60000))
        if best is None or r.fun < best.fun: best = r
    mu, ls, xi, lbeta = best.x
    return dict(mu=float(mu), sigma=float(math.exp(ls)), xi=float(xi), beta=float(math.exp(lbeta)),
                u=u, nll=float(best.fun))

cmp_out = {}
for name in ("z_res_all", "2p_logc"):
    y = np.asarray(samples[name], float)
    mu_n, sd_n, nll_n = norm_nll(y)
    nu, mut, st, nll_t = fit_t(y)
    n = len(y)
    aic_n = 2 * nll_n + 2 * 2; aic_t = 2 * nll_t + 2 * 3
    ll_n = stats.norm.logpdf(y, mu_n, sd_n)
    ll_t = stats.t.logpdf(y, nu, mut, st)
    v_t = vuong(ll_n, ll_t, 2, 3)
    sp = fit_spliced(y)
    ll_sp = spliced_logpdf(y, sp["mu"], sp["sigma"], sp["xi"], sp["beta"], sp["u"])
    sp_ok = np.all(np.isfinite(ll_sp))
    aic_sp = 2 * sp["nll"] + 2 * 4
    v_sp = vuong(ll_n, ll_sp, 2, 4) if sp_ok else dict(z=float("nan"), p=1.0, z_aic=float("nan"), p_aic=1.0, n=n)
    cmp_out[name] = dict(n=int(n), norm=dict(mu=mu_n, sigma=sd_n, nll=nll_n, aic=float(aic_n)),
                         t=dict(nu=nu, mu=mut, s=st, nll=nll_t, aic=float(aic_t)),
                         LR_norm_t=float(2 * (nll_n - nll_t)), dAIC_t=float(aic_t - aic_n),
                         vuong_norm_t=v_t,
                         spliced=dict(**sp, aic=float(aic_sp)),
                         dAIC_spliced=float(aic_sp - aic_n), vuong_norm_spliced=v_sp)
    print("  %-12s n=%3d | lognormal AIC=%.2f | t: nu=%.2f AIC=%.2f dAIC=%+.2f LR=%.2f Vuong z=%.2f p=%.3f"
          % (name, n, aic_n, nu, aic_t, aic_t - aic_n, 2 * (nll_n - nll_t), v_t["z"], v_t["p"]))
    print("  %-12s      | spliced-GPD: xi=%.2f u=%.3f AIC=%.2f dAIC=%+.2f Vuong z=%.2f p=%.3f"
          % ("", sp["xi"], sp["u"], aic_sp, aic_sp - aic_n, v_sp["z"], v_sp["p"]))
RES["model_comparison"] = cmp_out

# =============================================================== POWER ANALYSIS
print("\n=== (4) POWER: can n samples distinguish xi=0 from xi=0.17? ===")
def gpd_rvs(xi, beta, size):
    U = rng.random(size)
    if abs(xi) < 1e-12:
        return -beta * np.log(1 - U)
    return (beta / xi) * ((1 - U) ** (-xi) - 1)

def gen_spliced(n, xi, beta, u, w=0.1):
    """normal body (std) truncated below u with probability 1-w; GPD tail above u with
    probability w; density matched at u by beta = 1/(phi(u)/w) for numeric work."""
    y = np.empty(n)
    U = rng.random(n)
    tail = U < w
    y[tail] = u + gpd_rvs(xi, beta, int(tail.sum()))
    nb = int((~tail).sum())
    if nb:
        y[~tail] = stats.norm.ppf(rng.random(nb) * (1 - w))
    return y

def one_rep(n, kind, xi_alt, beta_alt, u_alt, frac=0.10):
    if kind == "h0":
        y = rng.normal(0, 1, n)
    else:
        y = gen_spliced(n, xi_alt, beta_alt, u_alt)
    k = max(8, int(round(frac * n)))
    ys = np.sort(y)[::-1]
    u = ys[k]
    ex = ys[:k] - u
    try:
        xi, beta, nll = gpd_fit(ex)
    except Exception:
        return dict(xi=np.nan, LR=np.nan, hill=np.nan)
    nll0 = k * math.log(float(ex.mean())) + k
    LR = max(0.0, 2 * (nll0 - nll))
    h = hill(y, k)
    return dict(xi=xi, LR=LR, hill=h)

# H1 calibration: density-matched spliced tail at q90 of N(0,1)
U90 = float(stats.norm.ppf(0.9))
BETA_STD = float(1.0 / (stats.norm.pdf(U90) / 0.10))   # density matching at u
print("  H1: u=%.4f (std), density-matched beta=%.4f, xi=0.17" % (U90, BETA_STD))
RES["power_setup"] = dict(u_std=U90, beta_density_matched=BETA_STD, xi_alt=0.17, frac=0.10)
NS = [147, 300, 600, 1200, 2400, 4800, 9600, 19200]
BREPS = 250
# full-model (lognormal vs spliced-GPD) test only on a subset (expensive)
FULL_MODEL_NS = {147, 600, 2400, 9600}
BFULL = 120

def fit_spliced_fast(y):
    u = float(np.quantile(y, 0.90))
    def nll(p):
        mu, ls, xi, lbeta = p
        sg = math.exp(ls); be = math.exp(lbeta)
        if sg <= 1e-6 or be <= 1e-6 or xi < -0.49 or xi > 0.99: return 1e10
        ll = spliced_logpdf(y, mu, sg, xi, be, u)
        if not np.all(np.isfinite(ll)): return 1e10
        return -float(np.sum(ll))
    r = optimize.minimize(nll, [float(np.mean(y)), math.log(float(np.std(y))), 0.1,
                                math.log(0.5 * float(np.std(y)))],
                          method="Nelder-Mead", options=dict(xatol=1e-6, fatol=1e-8, maxiter=4000))
    if not np.isfinite(r.fun): return None
    mu, ls, xi, lbeta = r.x
    return dict(mu=float(mu), sigma=float(math.exp(ls)), xi=float(xi), beta=float(math.exp(lbeta)),
                u=u, nll=float(r.fun))

def one_rep(n, kind, xi_alt, beta_alt, u_alt, frac=0.10, full_model=False):
    y = rng.normal(0, 1, n) if kind == "h0" else gen_spliced(n, xi_alt, beta_alt, u_alt)
    k = max(8, int(round(frac * n)))
    ys = np.sort(y)[::-1]
    u = ys[k]; ex = ys[:k] - u
    try:
        xi, beta, nll = gpd_fit(ex)
    except Exception:
        xi, beta, nll = 0.0, float(ex.mean()), 1e12
    nll0 = k * math.log(float(ex.mean())) + k
    LR = max(0.0, 2.0 * (nll0 - nll))
    h = hill(y, k)
    out = dict(xi=xi, LR=LR, hill=h)
    if full_model:
        mu_n, sd_n, nll_n = norm_nll(y)
        sp = fit_spliced_fast(y)
        if sp is not None:
            out["dAIC"] = float(2 * sp["nll"] + 8 - (2 * nll_n + 4))
    return out

power = []
for n in NS:
    h0 = [one_rep(n, "h0", 0.17, BETA_STD, U90, full_model=(n in FULL_MODEL_NS)) for _ in range(BREPS)]
    h1 = [one_rep(n, "h1", 0.17, BETA_STD, U90, full_model=False) for _ in range(BREPS)]
    x0 = np.array([r["xi"] for r in h0]); x1 = np.array([r["xi"] for r in h1])
    L0 = np.array([r["LR"] for r in h0]); L1 = np.array([r["LR"] for r in h1])
    H0h = np.array([r["hill"] for r in h0]); H1h = np.array([r["hill"] for r in h1])
    cx = float(np.nanquantile(x0, 0.95)); cl = float(np.nanquantile(L0, 0.95)); ch = float(np.nanquantile(H0h, 0.95))
    row = dict(n=int(n), n_u=max(8, int(round(0.1 * n))),
               H0=dict(xi_mean=float(np.nanmean(x0)), xi_q50=float(np.nanquantile(x0, .5)),
                       xi_q95=float(cx), xi_q05=float(np.nanquantile(x0, .05)),
                       LR_mean=float(np.nanmean(L0)), LR_q95=float(cl), LR_q99=float(np.nanquantile(L0, .99)),
                       P_LR_gt_chisq95=float(np.mean(L0 > 3.841)), hill_mean=float(np.nanmean(H0h))),
               H1=dict(xi_mean=float(np.nanmean(x1)), xi_q50=float(np.nanquantile(x1, .5)),
                       LR_mean=float(np.nanmean(L1)), hill_mean=float(np.nanmean(H1h))),
               power=dict(xi=float(np.mean(x1 > cx)), LR=float(np.mean(L1 > cl)), hill=float(np.mean(H1h > ch))),
               crit=dict(xi=cx, LR=cl, hill=ch))
    # full-model AIC test power (H1 reps with full model, done in a separate smaller loop)
    if n in FULL_MODEL_NS:
        h1f = [one_rep(n, "h1", 0.17, BETA_STD, U90, full_model=True) for _ in range(BFULL)]
        d0 = np.array([r["dAIC"] for r in h0 if "dAIC" in r])
        d1 = np.array([r["dAIC"] for r in h1f if "dAIC" in r])
        if len(d0) > 10 and len(d1) > 10:
            crit_d = float(np.quantile(d0, 0.05))
            row["full_model"] = dict(dAIC_H0_mean=float(np.mean(d0)), dAIC_H0_q05=crit_d,
                                     dAIC_H1_mean=float(np.mean(d1)), power=float(np.mean(d1 < crit_d)))
    power.append(row)
    pm = ("  fullmodel dAIC H0=%.1f[q05=%.1f] H1=%.1f pow=%.2f" % (row["full_model"]["dAIC_H0_mean"], row["full_model"]["dAIC_H0_q05"],
            row["full_model"]["dAIC_H1_mean"], row["full_model"]["power"])) if "full_model" in row else ""
    print("  n=%6d n_u=%5d | H0 xi=%.2f+-%.2f q95=%.2f LR_q95=%.2f | H1 xi=%.2f | power(xi)=%.2f power(LR)=%.2f%s"
          % (n, row["n_u"], row["H0"]["xi_mean"], float(np.nanstd(x0)), cx, cl, row["H1"]["xi_mean"],
             row["power"]["xi"], row["power"]["LR"], pm))
RES["power"] = power


def req_n(power_key, target=0.8):
    ns = np.array([r["n"] for r in power], float)
    pw = np.array([r["power"][power_key] for r in power], float)
    if pw.max() < target: return None
    i = int(np.argmax(pw >= target))
    if i == 0: return float(ns[0])
    lx = np.log(ns)
    x = lx[i - 1] + (target - pw[i - 1]) * (lx[i] - lx[i - 1]) / (pw[i] - pw[i - 1])
    return float(np.exp(x))
RES["req_n"] = {k: req_n(k) for k in ("xi", "LR", "hill")}
print("  required n for 80%% power: xi=%s  LR=%s  hill=%s  (n_u = 10%%)"
      % tuple(("%.0f" % RES["req_n"][k]) if RES["req_n"][k] else ">max" for k in ("xi", "LR", "hill")))
# observed statistics from the real data: p-values under the simulated H0 null at the SAME n
obs = {}
yobs2 = samples["2p_logc"]; n2obs = len(yobs2)
k2 = int(round(0.10 * n2obs)); ys2 = np.sort(yobs2)[::-1]
ex2 = ys2[:k2] - ys2[k2]
xi2o, beta2o, nll2o = gpd_fit(ex2)
nll02 = k2 * math.log(float(ex2.mean())) + k2
LR2o = max(0.0, 2 * (nll02 - nll2o))
h2o = hill(yobs2, k2)
# null at exactly that n (interpolate/nearby: simulate)
nn = n2obs
h0b = [one_rep(nn, "h0", 0.17, BETA_STD, U90) for _ in range(800)]
xb = np.array([r["xi"] for r in h0b]); Lb = np.array([r["LR"] for r in h0b]); Hb = np.array([r["hill"] for r in h0b])
obs = dict(n=n2obs, n_u=k2, xi=float(xi2o), beta=float(beta2o), LR=float(LR2o), hill=float(h2o),
           p_xi=float(np.mean(xb >= xi2o)), p_LR=float(np.mean(Lb >= LR2o)), p_hill=float(np.mean(Hb >= h2o)),
           null_xi_mean=float(np.mean(xb)), null_xi_q95=float(np.quantile(xb, .95)),
           null_LR_q95=float(np.quantile(Lb, .95)))
print("  OBSERVED 2p (n=%d, n_u=%d): xi=%.3f beta=%.3f LR=%.2f hill=%.3f" % (n2obs, k2, xi2o, beta2o, LR2o, h2o))
print("  simulated null p-values: p(xi)=%.3f  p(LR)=%.3f  p(hill)=%.3f   [H0 xi mean %.2f q95 %.2f; LR q95 %.2f]"
      % (obs["p_xi"], obs["p_LR"], obs["p_hill"], obs["null_xi_mean"], obs["null_xi_q95"], obs["null_LR_q95"]))
RES["observed_2p"] = obs

# =============================================================== PREDICTIONS
print("\n=== (5) two-scenario predictions of sup cbar vs Theta ===")
def theta_ll(NN, S=S2P):
    h = math.log(max(math.log(NN), math.e))
    eta = min(h * h * math.log(NN) ** 3 / (NN * S), 0.25)
    return 1.0 / (2 * math.sqrt(eta * (1 - eta))), eta

def lognorm_max_E(mu, sig, n):
    z = np.linspace(-40, 15, 40000)
    return float(np.trapezoid((1 - stats.norm.cdf(z) ** n) * sig * np.exp(mu + sig * z), z))

def lognorm_max_q(mu, sig, n, q):
    return float(np.exp(mu + sig * stats.norm.ppf(q ** (1.0 / n))))

def spliced_ppf(p, mu, sig, xi, beta, w=0.1):
    p = np.asarray(p, float)
    u = mu + sig * stats.norm.ppf(1 - w)
    out = np.empty_like(p)
    body = p <= 1 - w
    out[body] = mu + sig * stats.norm.ppf(p[body])
    pt = p[~body]
    out[~body] = u + (beta / xi) * (((1 - pt) / w) ** (-xi) - 1.0)
    return out

def spliced_max_E(mu, sig, xi, beta, n, w=0.1, draws=400000):
    """MC estimate of E[max]; NOTE: for xi>0 E[e^Y] diverges, so this is an
    unstable truncated integral -- report it only as a lower bound."""
    U = rng.random(draws)
    return float(np.mean(np.exp(spliced_ppf(U ** (1.0 / n), mu, sig, xi, beta, w))))

def spliced_max_q(mu, sig, xi, beta, n, q, w=0.1):
    return float(np.exp(spliced_ppf(q ** (1.0 / n), mu, sig, xi, beta, w)))

def n2p(X):
    # pi(X/2) exact via sieve for X<=1e8; use known values/estimate otherwise
    m = int(X // 2)
    if m <= 5 * 10 ** 7:
        bs = np.ones(m + 1, dtype=bool); bs[0:2] = False
        for p in range(2, int(m ** 0.5) + 1):
            if bs[p]: bs[p * p::p] = False
        return int(bs.sum())
    return int(m / math.log(m) * (1 + 1 / math.log(m) + 2 / math.log(m) ** 2))

mu_p, sd_p = mu2L, sd2L
U90p = mu_p + sd_p * U90
BETA_RAW = sd_p * BETA_STD   # density-matched at q90 in raw units
print("  lognormal 2p params (LOO): mu=%.4f sigma=%.4f ; GPD spliced: u=%.4f beta=%.4f xi=0.17"
      % (mu_p, sd_p, U90p, BETA_RAW))
pred = {}
for X in (10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9):
    n = n2p(X)
    th, eta = theta_ll(X)
    L = dict(n=n, E=lognorm_max_E(mu_p, sd_p, n), q05=lognorm_max_q(mu_p, sd_p, n, 0.05),
             q50=lognorm_max_q(mu_p, sd_p, n, 0.50), q95=lognorm_max_q(mu_p, sd_p, n, 0.95))
    G = dict(q05=spliced_max_q(mu_p, sd_p, 0.17, BETA_RAW, n, .05),
             q50=spliced_max_q(mu_p, sd_p, 0.17, BETA_RAW, n, .50),
             q95=spliced_max_q(mu_p, sd_p, 0.17, BETA_RAW, n, .95))
    G["E_note"] = "E[e^Y]=infinity when xi>0; finite-n MC integral is a lower bound"
    G["E_mc"] = spliced_max_E(mu_p, sd_p, 0.17, BETA_RAW, n)
    # local growth exponent d ln Q50 / d ln N = beta*(0.1*n/(-ln 0.5))^xi * (dln n/dln N)
    G["slope"] = float(BETA_RAW * (0.1 * n / math.log(2.0)) ** 0.17)
    pred[str(X)] = dict(n2p=n, Theta=th, eta=eta, lognorm=L, gpd017=G,
                        ratio_L=th / L["E"], ratio_G=th / G["q50"])
    print("  X=%.0e n2p=%9d Theta=%7.3f | LN E=%5.3f (%.3f/%.3f/%.3f) ratio=%.2f | GPD.17 q50=%8.2f [%.2f,%.2f] ratio(q50)=%.2f slope=%.2f"
          % (X, n, th, L["E"], L["q05"], L["q50"], L["q95"], th / L["E"],
             G["q50"], G["q05"], G["q95"], th / G["q50"], G["slope"]))
RES["predict"] = pred
# xi sensitivity of GPD scenario at 1e9
sens = {}
for xi in (0.05, 0.10, 0.17, 0.25, 0.35):
    n = pred[str(10 ** 9)]["n2p"]
    sens["%.2f" % xi] = dict(q50=spliced_max_q(mu_p, sd_p, xi, BETA_RAW, n, 0.5),
                             q05=spliced_max_q(mu_p, sd_p, xi, BETA_RAW, n, 0.05),
                             q95=spliced_max_q(mu_p, sd_p, xi, BETA_RAW, n, 0.95),
                             slope=float(BETA_RAW / xi * xi * (0.1 * n / math.log(2.0)) ** xi))
RES["xi_sensitivity_1e9"] = sens
print("  xi sensitivity (q50) at X=1e9:", {k: "%.1f" % v["q50"] for k, v in sens.items()})
# growth rates
def local_slope_theta(NN):
    return 0.5 - 1.5 / math.log(NN) - 1.0 / (math.log(NN) * math.log(math.log(NN)))
RES["growth"] = dict(theta_slope={str(X): local_slope_theta(X) for X in (10**6, 10**7, 10**8, 10**9)},
                     lognorm_slope={str(X): sd_p / math.sqrt(2 * math.log(pred[str(X)]["n2p"])) for X in (10**6, 10**7, 10**8, 10**9)},
                     gpd_slope_logN={})
for X in (10**6, 10**7, 10**8, 10**9):
    n = pred[str(X)]["n2p"]
    RES["growth"]["gpd_slope_logN"][str(X)] = float(BETA_RAW * (0.1 * n / math.log(2.0)) ** 0.17)
RES["growth"]["gpd_slope_logN"]["note"] = "d ln Q50 / d ln N under spliced GPD xi=0.17"
print("  growth slopes dln/dlnN: Theta=%.3f/%.3f/%.3f/%.3f  lognormal=%.4f/%.5f/%.4f  GPD=%.2f/%.2f/%.2f/%.2f"
      % (*[local_slope_theta(X) for X in (10**6, 10**7, 10**8, 10**9)],
         sd_p / math.sqrt(2 * math.log(pred[str(10**6)]["n2p"])),
         sd_p / math.sqrt(2 * math.log(pred[str(10**7)]["n2p"])),
         sd_p / math.sqrt(2 * math.log(pred[str(10**8)]["n2p"])),
         *[RES["growth"]["gpd_slope_logN"][str(X)] for X in (10**6, 10**7, 10**8, 10**9)]))

# =============================================================== verdict inputs
# Is xi=0 established at 95%? (equivalence test: 90% CI inside (-0.17,0.17))
prim90 = gpd_profile_ci(samples["z_res_all"][samples["z_res_all"] > np.quantile(samples["z_res_all"], 0.90)] -
                        np.quantile(samples["z_res_all"], 0.90), xis=np.linspace(-0.6, 0.6, 121))
# recompute 90% CI: threshold 2.706
y = samples["z_res_all"]; u = float(np.quantile(y, 0.90)); ex = y[y > u] - u
xi, beta, nll = gpd_fit(ex); xis = np.linspace(-0.6, 0.6, 121)
prof = []
for x in xis:
    def negll(lb): return gpd_nll(x, math.exp(lb), ex)
    lo = math.log(1e-8)
    hi = math.log(max(20 * ex.mean(), 1e-3))
    if x < 0: lo = max(lo, math.log(max(-x * ex.max() * 1.0000001, 1e-8)))
    if lo >= hi: prof.append(1e12); continue
    prof.append(float(optimize.minimize_scalar(negll, bounds=(lo, hi), method="bounded").fun))
prof = np.array(prof); nllmin = prof.min()
ok90 = prof <= nllmin + stats.chi2.ppf(0.90, 1)
ci90 = [float(xis[ok90].min()), float(xis[ok90].max())]
RES["equivalence"] = dict(u=u, xi=float(xi), beta=float(beta), ci90=ci90,
                          equivalent_to_0_at_0p17=bool(ci90[0] > -0.17 and ci90[1] < 0.17),
                          equivalent_to_0_at_0p10=bool(ci90[0] > -0.10 and ci90[1] < 0.10))
print("\n=== (6) verdict inputs ===")
print("  z_res q90 GPD: xi=%.3f 95%%CI=[%.2f,%.2f]  90%%CI=[%.2f,%.2f]" % (xi, prim["ci95"][0], prim["ci95"][1], ci90[0], ci90[1]))
print("  equivalence to 0 at +-0.17 (90%% CI inside): %s" % RES["equivalence"]["equivalent_to_0_at_0p17"])

with open(os.path.join(OUT, "tail_power.json"), "w") as f:
    json.dump(RES, f, indent=1)
print("\nwrote", os.path.join(OUT, "tail_power.json"))
