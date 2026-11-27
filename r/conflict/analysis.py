import json, math, os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "r", "conflict", "data")
os.makedirs(OUT, exist_ok=True)
LOG10 = math.log(10)

# ---------- our data (s-b, beta=1/8, T=10, dt=0.1) ----------
sb = json.load(open(os.path.join(ROOT, "s", "b", "summary.json")))
rows = []
for r in sb["rows"]:
    N = r["N"]; L = math.log(N)
    S = r["delta"] ** 2 * N / L ** 3
    rows.append(dict(N=N, S=S, delta=r["delta"], normT=r["normT"],
                     ratio=r["normT"] / r["delta"], L=L, ll=math.log(L),
                     sqrtN=math.sqrt(N), sqrtN_norm=r["normT"] * math.sqrt(N)))
rows.sort(key=lambda x: x["N"])
for x in rows:
    x["in_domain"] = x["N"] > math.exp(10)
    x["alpha"] = 1.0 / x["L"]
    x["claim2"] = x["L"] ** 2
    x["claim2_ratio_meas"] = x["claim2"] / x["sqrtN_norm"]
    x["claim2_ratio_curve"] = x["L"] ** 0.5 / (1.2 * math.sqrt(x["S"]))
    x["proof4"] = x["L"] ** 4
    x["proof4_ratio_meas"] = x["proof4"] / x["sqrtN_norm"]
    x["tau"] = math.log10(math.log10(math.log10(x["N"])))

# ---------- thresholds (all in log10 domain) ----------
def c_fit_log10(u):
    return (-1.2054 * u * math.log(u) - 4.044) / LOG10

def thresh(D, eps, C_u=1.0, A=2.0, S0=1.320443):
    d = eps / 3.0
    u = 2.0 + 6.0 * (D + 2.0) / eps
    lu = math.log10(u)
    log10_u_halfpow = (u / 2.0) * lu
    log10_llX_strict = math.log10(2.0 * C_u / (d * A)) + log10_u_halfpow
    log10_llX_fit = math.log10(2.0 * C_u / d) - c_fit_log10(u)
    log10_cub = math.log10(A) - (u / 2.0) * lu          # c_ub = A u^{-u/2}
    log10_cfit = c_fit_log10(u)
    base = math.log10(1.2 * math.sqrt(S0))
    log10_lnN_ub = (base - log10_cub) / (D + 0.5)
    log10_lnN_fit = (base - log10_cfit) / (D + 0.5)
    return dict(D=D, eps=eps, u=u, d=d, log10_u_halfpow=log10_u_halfpow,
                log10_llX_strict=log10_llX_strict, log10_llX_fit=log10_llX_fit,
                tau_X0=log10_llX_strict - math.log10(LOG10),
                tau_X0_fit=log10_llX_fit - math.log10(LOG10),
                log10_c_ub=log10_cub, log10_c_fit=log10_cfit,
                log10_lnN_star_ub=log10_lnN_ub, log10_lnN_star_fit=log10_lnN_fit,
                tau_star_ub=log10_lnN_ub - math.log10(LOG10),
                tau_star_fit=log10_lnN_fit - math.log10(LOG10))

th = [thresh(D, e) for (D, e) in [(2.0, 0.5), (2.0, 0.2), (2.0, 0.1), (1.0, 0.5)]]

# density illustrations
dens = []
for X in [1e4, 1e6, 1e10, 1e100, 1e1000]:
    L = math.log(X)
    dens.append(dict(log10X=math.log10(X), d_eps05=math.exp(-L ** 0.5),
                     d_eps01=math.exp(-L ** 0.1),
                     d_construct_eps05=math.exp(-L ** (0.5 / 3.0)),
                     log10_construct_eps05=-(L ** (1.0 / 6.0)) / LOG10))

# ---------- beta scan ----------
beta = {}
for fn in sorted(os.listdir(OUT)):
    if fn.startswith("beta_") and fn.endswith(".json"):
        j = json.load(open(os.path.join(OUT, fn)))
        beta[fn[:-5]] = j

out = dict(rows=rows, thresholds=th, densities=dens,
           beta={k: {kk: vv for kk, vv in v.items() if kk in
                     ("N", "alpha", "beta", "width", "normT", "HS", "reff", "ratio",
                      "delta", "SN", "T", "dt", "gmode", "pipeline", "herm", "secs")}
                 for k, v in beta.items()})
json.dump(out, open(os.path.join(OUT, "analysis.json"), "w"), indent=1)

print("=== OUR DATA (beta=1/8, T=10, dt=0.1) ===")
print("N       L       lnlnN  S        delta    ||T||    ||T||/delta  sqrtN*||T||  (R)?  N>e10  tau")
for x in rows:
    print("%6d %7.4f %6.4f %8.5f %8.5f %8.5f  %9.4f  %10.3f   %-4s  %-4s  %7.3f" % (
        x["N"], x["L"], x["ll"], x["S"], x["delta"], x["normT"], x["ratio"],
        x["sqrtN_norm"], "PASS" if x["normT"] <= x["delta"] else "fail",
        "YES" if x["in_domain"] else "no", x["tau"]))
print()
print("=== HEXAGON (D=2) vs OURS AT THE SAME N ===")
print("N      L^2claim  claim/meas  claim/(1.2delta)  L^4proof/meas")
for x in rows:
    print("%6d %9.2f %11.3f %17.3f %16.1f" % (
        x["N"], x["claim2"], x["claim2_ratio_meas"], x["claim2_ratio_curve"],
        x["proof4_ratio_meas"]))
print()
for T in th:
    print("D=%.1f eps=%.2f: u0=%.0f; log10 llX0_strict=%.2f (llX0=10^%.2f); "
          "tau_X0=%.2f" % (T["D"], T["eps"], T["u"], T["log10_llX_strict"],
                           T["log10_llX_strict"], T["tau_X0"]))
    print("        log10 llX0_fit=%.2f tau_fit=%.2f ; log10 c_ub=%.2f log10 c_fit=%.2f"
          % (T["log10_llX_fit"], T["tau_X0_fit"], T["log10_c_ub"], T["log10_c_fit"]))
    print("        log10(lnN*) ub=%.2f fit=%.2f ; tau* ub=%.2f fit=%.2f ; "
          "log10 N* ub=10^%.2f fit=10^%.2f"
          % (T["log10_lnN_star_ub"], T["log10_lnN_star_fit"], T["tau_star_ub"],
             T["tau_star_fit"], T["log10_lnN_star_ub"] - math.log10(LOG10) if False else T["log10_lnN_star_ub"] - 0.362,
             T["log10_lnN_star_fit"] - 0.362))
print()
print("=== BETA SCAN ===")
for k, v in sorted(beta.items()):
    print("%-22s N=%6d beta=%.4f pipe=%s ||T||=%.6f ratio=%.4f reff=%.2f"
          % (k, v["N"], v["beta"], v.get("pipeline", "?"), v["normT"], v["ratio"], v["reff"]))
print()
print("=== DENSITY ===")
for x in dens:
    print("log10X=%7.1f exp(-L^.5)=%.3e exp(-L^.1)=%.3e exp(-L^(1/6))=%.3e (log10=%.2f)"
          % (x["log10X"], x["d_eps05"], x["d_eps01"], x["d_construct_eps05"],
             x["log10_construct_eps05"]))
print()
print("tau our N:", [round(x["tau"], 3) for x in rows])
print("tau_X0_eps.5:", th[0]["tau_X0"], " tau_star ub/fit:", th[0]["tau_star_ub"], th[0]["tau_star_fit"])
