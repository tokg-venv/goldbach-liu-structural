"""t3/predict_all.py -- all-even-N sup predictions, heavy-tail alternatives, growth exponents.
Supplements t3/extremal.py. Writes t3/out/sup_compare.json
"""
import os, sys, json, math, time
import numpy as np
from scipy import stats

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "t3", "out")
rng = np.random.default_rng(7)
C2 = 0.6601618158468696; S2P = 2 * C2
RES = {}
aA, bA, sigA = 0.2531, -0.2867, 0.1176      # design-fit model M_A
muL, sdL = 0.1754, 0.1084                    # 2p lognormal LOO-90014
# load data
rows = []
with open(os.path.join(ROOT, "h2/c/data/combined.csv")) as f:
    hdr = f.readline().strip().split(","); R = [dict(zip(hdr, l.strip().split(","))) for l in f]
byN = {}
for r in R:
    n = int(float(r["N"]))
    if n not in byN or float(r["dt"]) < float(byN[n]["dt"]): byN[n] = r
N = np.array([float(v["N"]) for v in byN.values()]); c = np.array([float(v["c"]) for v in byN.values()])
S = np.array([float(v["S"]) for v in byN.values()]); om = np.array([int(float(v["omega"])) for v in byN.values()])
m2 = (np.abs(S - S2P) < 1.5e-3) & (om == 2)
ly2 = np.log(c[m2]); u_q90 = float(np.quantile(ly2, 0.90))

def logS_all_even(X):
    """log S(N) for every even N=2m, m=1..X/2, as float32 array indexed by m-1."""
    m = X // 2
    ls = np.zeros(m, dtype=np.float32)
    primes = None
    # primes up to m by sieve (bool)
    sieve = np.ones(m + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(m ** 0.5) + 1):
        if sieve[i]: sieve[i*i::i] = False
    primes = np.nonzero(sieve)[0]
    for q in primes:
        if q == 2: continue
        mant = math.log((q - 1.0) / (q - 2.0))
        ls[q - 1::q] += mant
    return ls + math.log(S2P)

def sup_lognormal(ls, a, b, sig):
    """sup over the whole population, via histogram + quadrature of P(sup>t)=1-exp(-Lambda(t))."""
    h, e = np.histogram(ls, bins=400)
    cc = 0.5 * (e[1:] + e[:-1])
    tg = np.exp(np.linspace(math.log(0.9), math.log(40.0), 1600))
    zz = (np.log(tg)[:, None] - a - b * cc[None, :]) / sig
    Lam = (h[None, :].astype(float) * stats.norm.sf(zz)).sum(axis=1)
    F = np.exp(-Lam)
    E = float(np.trapezoid(1 - F, tg)) + 0.9
    qq = {}
    for q in (0.05, 0.5, 0.95):
        j = int(np.argmin(np.abs(F - q)))
        qq[str(q)] = float(tg[j])
    return dict(E=E, q=qq, tg=[float(v) for v in tg[::4]], F=[float(v) for v in F[::4]], Lam=[float(v) for v in Lam[::4]])

print("=== all-even-N sup cbar: exact S(N) histogram + lognormal quadrature (M_A) ===")
ALL = {}
for X in (10**5, 10**6, 10**7, 10**8):
    t0 = time.time()
    ls = logS_all_even(X)
    r = sup_lognormal(ls, aA, bA, sigA)
    ALL[str(X)] = dict(n_even=int(X // 2), E=r["E"], q=r["q"], seconds=float(time.time() - t0),
                       logS_mean=float(ls.mean()), logS_std=float(ls.std()),
                       logS_max=float(ls.max()), frac_near_min=float((ls <= math.log(S2P) + 0.022).mean()))
    print("  X=%9.0e n_even=%d  E[sup]=%.3f q05=%.3f q50=%.3f q95=%.3f  (logS mean %.3f, frac<=1.02*min %.2f, %.0fs)"
          % (X, X // 2, r["E"], r["q"]["0.05"], r["q"]["0.5"], r["q"]["0.95"], ls.mean(), ALL[str(X)]["frac_near_min"], ALL[str(X)]["seconds"]))
    del ls
RES["all_even_sup"] = ALL
# 2p-only predictions (for comparison)
def lognorm_max_E(mu, sigma, n):
    z = np.linspace(-40, 15, 30000)
    return float(np.trapezoid((1 - stats.norm.cdf(z) ** n) * sigma * np.exp(mu + sigma * z), z))
def lognorm_max_q(mu, sigma, n, q):
    return float(np.exp(mu + sigma * stats.norm.ppf(q ** (1.0 / n))))
def prime_count(n):
    if n < 2: return 0
    bs = np.ones(n + 1, dtype=bool); bs[0:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if bs[p]: bs[p*p::p] = False
    return int(bs.sum())
np2 = {X: prime_count(X // 2) for X in (10**5, 10**6, 10**7, 10**8)}
RES["two_p_sup"] = {}
print("\n=== 2p controlled family: sup over N<=X, n=pi(X/2) ===")
for X, n in np2.items():
    E = lognorm_max_E(muL, sdL, n); qs = {str(q): lognorm_max_q(muL, sdL, n, q) for q in (0.05, 0.5, 0.95)}
    RES["two_p_sup"][str(X)] = dict(n2p=int(n), E=float(E), q=qs)
    print("  X=%9.0e n2p=%8d E=%.3f q05=%.3f q50=%.3f q95=%.3f" % (X, n, E, qs["0.05"], qs["0.5"], qs["0.95"]))

# ---------- heavy-tail stress tests ----------
xi, beta, n_u, n_old = 0.170, 0.0558, 15, 145
def gpd_max_q(xi, beta, u, n, q):
    RHS = (-math.log(q)) / (n * (n_u / n_old))
    t = (beta / xi) * (RHS ** (-xi) - 1) if abs(xi) > 1e-9 else -beta * math.log(RHS)
    return math.exp(u + t)
def theta_ll(Nv):
    hv = math.log(math.log(Nv)); et = hv ** 2 * math.log(Nv) ** 3 / (Nv * S2P)
    return 1 / (2 * math.sqrt(min(et, .25) * (1 - min(et, .25)))), et
print("\n=== heavy-tail stress: GPD(xi_hat=0.170) vs Theta (h=loglogN) ===")
stress = {}
for X in (10**4, 2e4, 3e4, 5e4, 1e5, 2e5, 3e5, 5e5, 1e6, 2e6, 1e7, 1e8):
    n = max(2, int(round(X / (2 * math.log(max(X / 2, 3))))))
    Th, et = theta_ll(X)
    g = {str(q): float(gpd_max_q(xi, beta, u_q90, n, q)) for q in (0.05, 0.5, 0.95)}
    g0 = {str(q): float(gpd_max_q(0.0, beta, u_q90, n, q)) for q in (0.05, 0.5, 0.95)}
    stress[str(X)] = dict(n2p=int(n), Theta=float(Th), eta=float(et), gpd=g, gpd_xi0=g0)
    print("  N=%9.0e n2p=%7d Theta=%7.3f | GPD xi=.17: q05=%6.2f q50=%6.2f q95=%7.2f | xi=0: q50=%6.2f"
          % (X, n, Th, g["0.05"], g["0.5"], g["0.95"], g0["0.5"]))
RES["heavy_tail_stress"] = dict(xi=xi, beta=beta, u=u_q90, scan=stress)
# where does GPD(xi=.17) median max cross Theta? (ratio=1)
def ratio(Nv):
    n = max(2, Nv / (2 * math.log(max(Nv / 2, 3))))
    Th, _ = theta_ll(Nv)
    return gpd_max_q(xi, beta, u_q90, n, 0.5) / Th
cross = []
for a, b in ((2e4, 3e4), (5e5, 1e6), (1e6, 2e6)):
    lo, hi = a, b
    for _ in range(60):
        mid = math.sqrt(lo * hi)
        if ratio(mid) > 1: lo = mid
        else: hi = mid
    cross.append(float(math.sqrt(lo * hi)))
print("  ratio=1 crossings (GPD xi=.17 vs Theta): N ~ %.3g (enter risk) and %.3g (leave risk)" % (cross[0], cross[1]))
RES["heavy_tail_stress"]["crossings"] = cross

# ---------- growth exponents ----------
print("\n=== growth exponents d log(...)/d log N ===")
grow = {}
for X in (10**6, 10**7, 10**8):
    lx = math.log(X)
    sl_theta = 0.5 - 1.5 / lx - 1.0 / (lx * math.log(lx))
    n = np2[X]
    sl_env = sdL / math.sqrt(2 * math.log(n)) * (1 - 1.0 / lx)
    grow[str(X)] = dict(theta_exponent=float(sl_theta), envelope_exponent=float(sl_env),
                        ratio=float(sl_theta / sl_env))
    print("  X=%9.0e  dlnTheta/dlnN=%.3f  dln E[max]/dlnN=%.4f  ratio=%.1f" % (X, sl_theta, sl_env, sl_theta / sl_env))
RES["growth_exponents"] = grow
# empirical slope of Theta over the data range and of per-decade maxima
print("  empirical: per-decade maxima of cbar:", [(int(lo), round(float(c[(N >= lo) & (N < hi)].max()), 3))
      for lo, hi in ((3e3, 1e4), (1e4, 1e5), (1e5, 7.1e5))])
json.dump(RES, open(os.path.join(OUT, "sup_compare.json"), "w"), indent=1, default=float)
print("\nwrote", os.path.join(OUT, "sup_compare.json"))
