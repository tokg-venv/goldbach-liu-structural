
"""Build w2/analyze_tail2.py from w1/analyze_tail.py by surgical, asserted replacements.
Run:  ./.venv/bin/python w2/make_analyze2.py
"""
import os, io
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
src = open(os.path.join(ROOT, "w1", "analyze_tail.py")).read()

def slice_replace(s, start_marker, end_marker, new_text, keep_end=True):
    i = s.index(start_marker)
    j = s.index(end_marker, i)
    tail = s[j:] if keep_end else s[j+len(end_marker):]
    return s[:i] + new_text + tail

# ---------- 1) output paths ----------
src = src.replace(
    'OUT = os.path.join(ROOT, "w1", "out")',
    'W1OUT = os.path.join(ROOT, "w1", "out")   # w1 verified outputs (low-N sample + T/dt checks)\n'
    'OUT = os.path.join(ROOT, "w2", "out")      # w2 outputs (new high-N scan + analysis)')

# ---------- 2) data loader (reuse w1 678 points; add w2 high-N scan) ----------
new_loader = '''
def load_all():
    """w2 sample = w1's 678 verified points (low-N stratum, REUSED, not recomputed)
    + new high-N scan in (35978, 70000] from w2/out/scan_w2_*.jsonl (lead 4 shards + takeover)."""
    recs = {}
    dw = json.load(open(os.path.join(W1OUT, "data_used.json")))
    for N, c, src_ in zip(dw["N"], dw["c"], dw["src"]):
        recs[int(N)] = dict(N=int(N), c=float(c), SN=S2P, T=10.0, dt=0.1, src="w1")
    n_new = 0
    allc = {}
    for fn in sorted(glob.glob(os.path.join(OUT, "scan_w2_*.jsonl"))):
        for line in open(fn):
            try: r = json.loads(line)
            except Exception: continue
            N = int(r["N"]); allc.setdefault(N, []).append(float(r["c"]))
            recs[N] = dict(N=N, c=float(r["c"]), SN=float(r["SN"]),
                           T=float(r["T"]), dt=float(r["dt"]), src="w2",
                           secs=r.get("secs"), herm=r.get("herm"),
                           nch=r.get("nch"), phiN=r.get("phiN"), fam=r.get("fam"))
            n_new += 1
    dups = {N: v for N, v in allc.items() if len(v) > 1}
    dupinfo = dict(n_records=int(sum(len(v) for v in allc.values())), n_unique=int(len(allc)),
                   n_duplicate_N=int(len(dups)),
                   max_abs_rel_diff=float(max((max(v) / min(v) - 1.0) for v in dups.values())) if dups else 0.0)
    return recs, n_new, dupinfo
'''
src = slice_replace(src, "def load_all():", "recs, n_new = load_all()", new_loader + "\n")
src = src.replace("recs, n_new = load_all()", "recs, n_new, dupinfo = load_all()")
assert "src=\"w1\"" in src and "data_used.json" in src

# ---------- 2b) 30-point homogeneity sample: prefer points that carry herm ----------
old30 = 'sub30 = [dict(N=int(r["N"]), c=float(r["c"]), SN=float(r["SN"]), nch=r.get("nch"),\n              herm=r.get("herm"), secs=r.get("secs"), src=r["src"]) for r in rows[:30]]'
new30 = 'rows_h = [r for r in rows if r.get("herm") is not None]\nsub30 = [dict(N=int(r["N"]), c=float(r["c"]), SN=float(r["SN"]), nch=r.get("nch"),\n              herm=r.get("herm"), secs=r.get("secs"), src=r["src"]) for r in (rows_h or rows)[:30]]'
assert src.count(old30) == 1, "sub30 anchor not found"
src = src.replace(old30, new30)

# ---------- 3) N range widened ----------
assert src.count("    if not (20000 <= N <= 45000): continue") == 1
src = src.replace("    if not (20000 <= N <= 45000): continue",
                  "    if not (20000 <= N <= 70000): continue")

# ---------- 4) composition dict ----------
new_comp = '''comp = dict(n=int(n), Nmin=int(Narr.min()), Nmax=int(Narr.max()),
            n_w1=int((srca == "w1").sum()), n_w2=int((srca == "w2").sum()),
            n_low_stratum=int((Narr <= 35978).sum()), n_high_stratum=int((Narr > 35978).sum()),
            high_stratum_coverage=float((srca == "w2").sum() / 1668.0),
            dedupe=dupinfo)
'''
src = slice_replace(src, "comp = dict(n=int(n), Nmin=int(Narr.min())", "RES[\"composition\"] = comp", new_comp)
src = src.replace(
    '''log("data: n=%d  N in [%d,%d]  (u1=%d, w1-new=%d)  new records loaded=%d"
    % (n, Narr.min(), Narr.max(), int((srca == "u1").sum()), int((srca == "w1").sum()), n_new))''',
    '''log("data: n=%d  N in [%d,%d]  (w1-reused=%d, w2-new=%d)  new records loaded=%d"
    % (n, Narr.min(), Narr.max(), int((srca == "w1").sum()), int((srca == "w2").sum()), n_new))
log("  duplicate-N reproductions by independent processes: %d (max relative c-diff %.2e)"
    % (dupinfo["n_duplicate_N"], dupinfo["max_abs_rel_diff"]))''')

# ---------- 5) wider Hill reporting ----------
assert src.count("for k in (10, 15, 20, 30, 40, 50, 75, 100):") == 1
src = src.replace("for k in (10, 15, 20, 30, 40, 50, 75, 100):",
                  "for k in (10, 15, 20, 30, 40, 50, 75, 100, 150, 200):")

# ---------- 6) load_check reads w1 dir ----------
assert src.count('    p = os.path.join(OUT, fn)') == 1
src = src.replace('    p = os.path.join(OUT, fn)', '    p = os.path.join(W1OUT, fn)')

# ---------- 7) insert w2 N-mixing / stratified block after observed GPD scan ----------
NMIX = '''
# =============================================================== w2: N-mixing control (pre-registered)
# LOW stratum = [22054,35978] = w1's reused sample; HIGH stratum = (35978,70000] = new scan.
log("\\n=== w2: N-mixing control: low-N vs high-N subintervals ===")
LOW_HI = 35978
m_lo = Narr <= LOW_HI
m_hi = Narr > LOW_HI
ylo, yhi = y[m_lo], y[m_hi]
Nlo, Nhi = Narr[m_lo], Narr[m_hi]

def perm_diff(a, b, B=4000):
    obs = float(np.mean(b) - np.mean(a))
    pool = np.concatenate([a, b]); na = len(a)
    c2 = 0; c1 = 0
    for _ in range(B):
        rng.shuffle(pool)
        d = float(np.mean(pool[na:]) - np.mean(pool[:na]))
        if abs(d) >= abs(obs): c2 += 1
        if d >= obs: c1 += 1
    return obs, (1.0 + c2) / (B + 1.0), (1.0 + c1) / (B + 1.0)

ks2 = stats.ks_2samp(ylo, yhi)
dmean, p_mean2, p_mean1 = perm_diff(ylo, yhi)
med_lo, med_hi = float(np.median(ylo)), float(np.median(yhi))
sl_lo, ic_lo, r_lo, p_lo, se_lo = stats.linregress(np.log(Nlo), ylo)
sl_hi, ic_hi, r_hi, p_hi, se_hi = stats.linregress(np.log(Nhi), yhi)
ks_p_perm = float("nan")
try:
    BKS = 600; cnt = 0
    pool = np.concatenate([ylo, yhi]); na = len(ylo)
    for _ in range(BKS):
        rng.shuffle(pool)
        if stats.ks_2samp(pool[:na], pool[na:]).statistic >= ks2.statistic: cnt += 1
    ks_p_perm = (1.0 + cnt) / (BKS + 1.0)
except Exception:
    pass
log("  low: n=%d mean=%.4f sd=%.4f median=%.4f ; high: n=%d mean=%.4f sd=%.4f median=%.4f"
    % (len(ylo), ylo.mean(), ylo.std(ddof=1), med_lo, len(yhi), yhi.mean(), yhi.std(ddof=1), med_hi))
log("  mean diff (high-low)=%+.4f perm p2=%.3f p1=%.3f ; median diff=%+.4f"
    % (dmean, p_mean2, p_mean1, med_hi - med_lo))
log("  KS D=%.4f asymptotic p=%.3f permutation p=%.3f" % (ks2.statistic, ks2.pvalue, ks_p_perm))
log("  slope vs logN: low=%+.4f+-%.4f (p=%.3f) ; high=%+.4f+-%.4f (p=%.3f) ; all=%+.4f+-%.4f (p=%.3f)"
    % (sl_lo, se_lo, p_lo, sl_hi, se_hi, p_hi, sl, se, pv))
RES["nmixing"] = dict(
    low=dict(n=int(len(ylo)), Nmin=int(Nlo.min()), Nmax=int(Nlo.max()),
             mean=float(ylo.mean()), sd=float(ylo.std(ddof=1)), median=med_lo,
             slope=float(sl_lo), slope_se=float(se_lo), slope_p=float(p_lo)),
    high=dict(n=int(len(yhi)), Nmin=int(Nhi.min()), Nmax=int(Nhi.max()),
              mean=float(yhi.mean()), sd=float(yhi.std(ddof=1)), median=med_hi,
              slope=float(sl_hi), slope_se=float(se_hi), slope_p=float(p_hi)),
    mean_diff=float(dmean), mean_diff_p2=float(p_mean2), mean_diff_p1=float(p_mean1),
    median_diff=float(med_hi - med_lo),
    ks_D=float(ks2.statistic), ks_p_asym=float(ks2.pvalue), ks_p_perm=float(ks_p_perm),
    pooled_slope=float(sl), pooled_slope_se=float(se), pooled_slope_p=float(pv))

def gpd_est(yv, q=0.90):
    ex = thr_exceed(yv, q)
    f = gpd_lr0(ex)
    pr = gpd_profile(ex)
    return dict(q=float(q), n=int(len(yv)), n_u=int(len(ex)), xi=float(f["xi"]), beta=float(f["beta"]),
                LR=float(f["LR"]), ci90=pr.get("ci90"), ci95=pr.get("ci95"), ucb95=pr.get("ucb95"))

def hw(est):
    lo, hi = est["ci90"]
    return float(max(est["xi"] - lo, hi - est["xi"]))

log("\\n--- stratified GPD q90/q95 (low vs high stratum; merged for reference) ---")
strat = dict(pooled_q90=dict(xi=float(obs_tab[QS.index(0.90)]["xi"]), ci90=obs_tab[QS.index(0.90)]["ci90"]),
             pooled_q95=dict(xi=float(obs_tab[QS.index(0.95)]["xi"]), ci90=obs_tab[QS.index(0.95)]["ci90"]))
for nm, yv in (("low", ylo), ("high", yhi)):
    e90 = gpd_est(yv, 0.90); e95 = gpd_est(yv, 0.95)
    strat[nm + "_q90"] = e90; strat[nm + "_q95"] = e95
    log("  %s n=%d q90 xi=%+.3f CI90=[%+.3f,%+.3f] h=%.3f | q95 xi=%+.3f CI90=[%+.3f,%+.3f] h=%.3f"
        % (nm, e90["n"], e90["xi"], e90["ci90"][0], e90["ci90"][1], hw(e90),
           e95["xi"], e95["ci90"][0], e95["ci90"][1], hw(e95)))

qidx = np.argsort(Narr)
blocks = np.array_split(qidx, 4)
blk = []
for bi, idx in enumerate(blocks):
    yb = y[idx]; e = gpd_est(yb, 0.90)
    blk.append(dict(block=bi + 1, n=int(len(idx)), Nmin=int(Narr[idx].min()), Nmax=int(Narr[idx].max()),
                    mean=float(yb.mean()), xi_q90=e["xi"], ci90=e["ci90"], n_u=e["n_u"]))
    log("  block %d: N=[%d,%d] n=%d mean=%+.4f q90 xi=%+.3f CI90=[%+.3f,%+.3f]"
        % (bi + 1, Narr[idx].min(), Narr[idx].max(), len(idx), yb.mean(), e["xi"], e["ci90"][0], e["ci90"][1]))
strat["blocks_q90"] = blk

xN = np.log(Narr)
y_adj = y - sl * (xN - xN.mean())
e_adj90 = gpd_est(y_adj, 0.90); e_adj95 = gpd_est(y_adj, 0.95)
y_blk = y - np.concatenate([np.full(len(idx), np.mean(y[idx])) for idx in blocks])
e_blk90 = gpd_est(y_blk, 0.90)
y_str = np.where(m_lo, y - ylo.mean(), y - yhi.mean())
e_str90 = gpd_est(y_str, 0.90)
strat["adj_q90"] = e_adj90; strat["adj_q95"] = e_adj95
strat["blkcenter_q90"] = e_blk90; strat["strcenter_q90"] = e_str90
log("  N-adjusted (global detrend, q90): xi=%+.3f CI90=[%+.3f,%+.3f] h=%.3f"
    % (e_adj90["xi"], e_adj90["ci90"][0], e_adj90["ci90"][1], hw(e_adj90)))
log("  block-centered (q90): xi=%+.3f CI90=[%+.3f,%+.3f] ; stratum-centered (q90): xi=%+.3f"
    % (e_blk90["xi"], e_blk90["ci90"][0], e_blk90["ci90"][1], e_str90["xi"]))

sev = []
for nm in ("low", "high"):
    lo_, hi_ = strat[nm + "_q90"]["ci90"]
    sev.append((strat[nm + "_q90"]["xi"], (hi_ - lo_) / 3.92))
wgt = np.array([1.0 / s ** 2 for _, s in sev]); xis = np.array([x for x, _ in sev])
xiw = float(np.sum(wgt * xis) / np.sum(wgt)); sew = float(1.0 / math.sqrt(np.sum(wgt)))
Q = float(np.sum(((xis - xiw) / np.array([s for _, s in sev])) ** 2))
strat["meta_combined_q90"] = dict(xi=xiw, se=sew, ci90=[xiw - 1.645 * sew, xiw + 1.645 * sew],
                                  Q=Q, Q_p=float(stats.chi2.sf(Q, 1)))
log("  meta-combined q90: xi=%+.3f +- %.3f (90%%CI [%+.3f,%+.3f]) ; heterogeneity Q=%.2f p=%.3f"
    % (xiw, sew, xiw - 1.645 * sew, xiw + 1.645 * sew, Q, strat["meta_combined_q90"]["Q_p"]))

pooled_xi = float(obs_tab[QS.index(0.90)]["xi"])
pooled_h = hw(dict(xi=pooled_xi, ci90=obs_tab[QS.index(0.90)]["ci90"]))
comparisons = {}
for kk in ("low_q90", "high_q90", "meta_combined_q90", "adj_q90", "blkcenter_q90", "strcenter_q90"):
    e = strat[kk]; xi_e = e["xi"]; h_e = hw(e) if e.get("ci90") else float("nan")
    same_sign = bool(np.sign(pooled_xi) == np.sign(xi_e))
    comparisons[kk] = dict(xi=float(xi_e), h90=float(h_e), diff=float(xi_e - pooled_xi),
                           same_sign=same_sign,
                           flag_partial=bool(abs(xi_e - pooled_xi) > 0.5 * max(pooled_h, h_e)),
                           flag_sign=bool((not same_sign) and abs(xi_e - pooled_xi) > 0.5 * min(pooled_h, h_e)))
inconsistent = any(v["flag_partial"] or v["flag_sign"] for v in comparisons.values())
strat["consistency"] = dict(pooled_xi=pooled_xi, pooled_h90=pooled_h, comparisons=comparisons,
                            inconsistent=bool(inconsistent))
log("  consistency vs pooled (pooled xi=%+.3f h90=%.3f): %s -> inconsistent=%s"
    % (pooled_xi, pooled_h,
       {k: "%+.3f" % (v["xi"] - pooled_xi) for k, v in comparisons.items()}, inconsistent))
RES["stratified"] = strat

log("\\n--- N-mixing simulation: does an estimated logN drift bias pooled xi_q90? ---")
BMIX = int(os.environ.get("W2_BMIX", "400"))
mix = {}
for nm, bsl in (("nodrift", 0.0), ("fitted", float(sl)), ("w1_slope", -0.0502)):
    xs_ = []
    for b_ in range(BMIX):
        yb = rng.normal(mu, sd, n) + bsl * (np.log(Narr) - np.log(Narr).mean())
        try: xs_.append(gpd_lr0(thr_exceed(yb, 0.90))["xi"])
        except Exception: pass
    xs_ = np.array(xs_)
    mix[nm] = dict(slope=float(bsl), mean=float(np.mean(xs_)), sd=float(np.std(xs_)),
                   q05=float(np.quantile(xs_, 0.05)), q50=float(np.quantile(xs_, 0.50)),
                   q95=float(np.quantile(xs_, 0.95)))
    log("  slope=%+.4f: E[xi_q90]=%+.3f sd=%.3f q05..q95=[%+.3f,%+.3f]"
        % (bsl, mix[nm]["mean"], mix[nm]["sd"], mix[nm]["q05"], mix[nm]["q95"]))
mix["bias_fitted_minus_nodrift"] = float(mix["fitted"]["mean"] - mix["nodrift"]["mean"])
mix["bias_w1_minus_nodrift"] = float(mix["w1_slope"]["mean"] - mix["nodrift"]["mean"])
RES["nmix_sim"] = mix
log("  drift-induced bias on pooled xi(q90): %+.3f (fitted) / %+.3f (w1 slope)"
    % (mix["bias_fitted_minus_nodrift"], mix["bias_w1_minus_nodrift"]))

try:
    u2p = os.path.join(ROOT, "h2", "c", "data", "scan_S4.jsonl")
    xc = []
    for line in open(u2p):
        try: r = json.loads(line)
        except Exception: continue
        N = int(r["N"])
        if N in recs and 35978 < N <= 70000:
            xc.append(dict(N=N, c_u2=float(r["c"]), c_w2=float(recs[N]["c"]),
                           rel=float(recs[N]["c"] / r["c"] - 1.0)))
    if xc:
        log("\\n--- cross-check vs u2/h2c independent records in the new range (n=%d) ---" % len(xc))
        for e in xc:
            log("  N=%d c_u2=%.5f c_w2=%.5f rel=%+.2e" % (e["N"], e["c_u2"], e["c_w2"], e["rel"]))
        RES["crosscheck_u2"] = dict(n=len(xc), max_abs_rel=float(max(abs(e["rel"]) for e in xc)), pairs=xc)
except Exception as ex:
    log("cross-check vs u2 failed: %r" % (ex,))

'''
assert src.count('RES["gpd_observed"] = obs_tab') == 1
src = src.replace('RES["gpd_observed"] = obs_tab', 'RES["gpd_observed"] = obs_tab\n' + NMIX)

# ---------- 8) replace verdict block ----------
VERDICT = '''# =============================================================== w2 verdict (pre-registered, w2/prereg.md)
log("\\n=== W2 PRE-REGISTERED VERDICT ===")
glob = RES["global_tests"]
glob_sp = RES["global_sp"]
sig_global = glob["p_bonf"] < 0.05
sig_sp = glob_sp["p_bonf"] < 0.05
xi90 = obs_tab[QS.index(0.90)]
xi95 = obs_tab[QS.index(0.95)]

def halfwidth(t):
    lo, hi = t["ci90"]
    return float(max(t["xi"] - lo, hi - t["xi"]))

h90 = halfwidth(xi90); h95 = halfwidth(xi95)
contains0_90 = bool(xi90["ci90"][0] <= 0.0 <= xi90["ci90"][1])
contains0_95 = bool(xi95["ci90"][0] <= 0.0 <= xi95["ci90"][1])
# alternative width conventions (reported side by side; prereg primary = profile max-side h90)
h90_half = float((xi90["ci90"][1] - xi90["ci90"][0]) / 2.0)
se_null90 = float(h0["xi_sd"][4])
ci_asym90 = [float(xi90["xi"] - 1.645 * se_null90), float(xi90["xi"] + 1.645 * se_null90)]
h90_asym = float(1.645 * se_null90)
# supplementary: percentile bootstrap CI for xi(q90) (robustness only, NOT pre-registered)
try:
    BBOOT = int(os.environ.get("W2_BBOOT", "300"))
    xb = []
    for b_ in range(BBOOT):
        idx = rng.integers(0, n, n)
        try: xb.append(gpd_lr0(thr_exceed(y[idx], 0.90))["xi"])
        except Exception: pass
    xb = np.array(xb)
    boot_ci90 = [float(np.quantile(xb, 0.05)), float(np.quantile(xb, 0.95))]
    boot_h90 = float(max(boot_ci90[1] - xi90["xi"], xi90["xi"] - boot_ci90[0]))
except Exception:
    boot_ci90 = [float("nan"), float("nan")]; boot_h90 = float("nan")
# drop-top-1 robustness (both nulls), needed for the major-negative branch
cond_d = False; cond_d_sp = False
try:
    y_d1 = np.sort(y)[::-1][1:]
    xs = np.array([gpd_lr0(thr_exceed(y_d1, q))["xi"] for q in QS])
    means = np.array([np.nanmean(sim_xi[:, j]) for j in gi]); sds = np.array([np.nanstd(sim_xi[:, j]) for j in gi]); sds[sds <= 0] = 1.0
    z_d1 = float(np.nanmax((xs[gi] - means) / sds))
    zsim = np.nanmax((sim_xi[:, gi] - means) / sds, axis=1)
    p_d1 = (1.0 + float(np.sum(zsim[np.isfinite(zsim)] >= z_d1))) / (np.isfinite(zsim).sum() + 1.0)
    cond_d = (3.0 * p_d1) < 0.05
    m_sp = np.array([np.nanmean(sim_xi_sp[:, j]) for j in gi]); s_sp = np.array([np.nanstd(sim_xi_sp[:, j]) for j in gi]); s_sp[s_sp <= 0] = 1.0
    z_d1_sp = float(np.nanmax((xs[gi] - m_sp) / s_sp))
    zsim_sp = np.nanmax((sim_xi_sp[:, gi] - m_sp) / s_sp, axis=1)
    p_d1_sp = (1.0 + float(np.sum(zsim_sp[np.isfinite(zsim_sp)] >= z_d1_sp))) / (np.isfinite(zsim_sp).sum() + 1.0)
    cond_d_sp = (3.0 * p_d1_sp) < 0.05
    RES["verdict_extra"] = dict(p_global_xi_drop1=p_d1, z_drop1=z_d1, p_global_xi_drop1_sp=p_d1_sp, z_drop1_sp=z_d1_sp)
except Exception as ex:
    RES["verdict_extra"] = dict(p_global_xi_drop1=None, error=repr(ex))
strat_consistent = not RES["stratified"]["consistency"]["inconsistent"]
cond_D1 = bool(h90 <= 0.17 and contains0_90 and strat_consistent)
cond_D2 = bool((not contains0_90) and xi90["xi"] > 0 and sig_global and sig_sp
               and cond_d and cond_d_sp and strat_consistent)
if cond_D1:
    verdict = "D1_XI_ZERO_EQUIVALENT_TIGHT"
elif cond_D2:
    verdict = "D2_XI_POS_SIGNIFICANT"
else:
    verdict = "D3_UNDETERMINED"
sub = ""
if verdict == "D3_UNDETERMINED":
    if contains0_90 and h90 > 0.17:
        sub = "CI contains 0 but h90=%.3f > 0.17: equivalence NOT established; report required n" % h90
    elif (not contains0_90) and xi90["xi"] > 0:
        sub = "xi>0 point estimate but not significant under BOTH nulls or not drop-max robust"
    elif (not contains0_90) and xi90["xi"] <= 0:
        sub = "xi<0 point estimate (thin tail); no positive-tail signal"
    else:
        sub = "other"
n_need_obs = float(n * (h90 / 0.17) ** 2) if h90 > 0 else float(n)
RES["verdict"] = dict(verdict=verdict, subclass=sub,
                      xi_q90=float(xi90["xi"]), ci90_q90=[float(v) for v in xi90["ci90"]],
                      h90_q90=float(h90), contains0_q90=bool(contains0_90),
                      xi_q95=float(xi95["xi"]), ci90_q95=[float(v) for v in xi95["ci90"]],
                      h95_q95=float(h95), contains0_q95=bool(contains0_95),
                      sig_global_ln=bool(sig_global), sig_global_sp=bool(sig_sp),
                      p_bonf_ln=float(glob["p_bonf"]), p_bonf_sp=float(glob_sp["p_bonf"]),
                      cond_d_dropmax=bool(cond_d), cond_d_dropmax_sp=bool(cond_d_sp),
                      strat_consistent=bool(strat_consistent),
                      h90_halfwidth_q90=float(h90_half),
                      se_null_q90=float(se_null90), ci90_asym_q90=ci_asym90, h90_asym=float(h90_asym),
                      boot_ci90_q90=boot_ci90, boot_h90=float(boot_h90), B_boot=int(os.environ.get("W2_BBOOT", "300")),
                      n_need_h90_0p17_observed_scaling=n_need_obs,
                      n_need_h90_halfwidth_0p17=float(n * (h90_half / 0.17) ** 2),
                      n_need_h90_asym_0p17=float(n * (h90_asym / 0.17) ** 2),
                      MDE80=RES["power"]["MDE80"])
log("  pooled q90: xi=%+.3f CI90=[%+.3f,%+.3f] h90=%.3f contains0=%s"
    % (xi90["xi"], xi90["ci90"][0], xi90["ci90"][1], h90, contains0_90))
log("  pooled q95: xi=%+.3f CI90=[%+.3f,%+.3f] h90=%.3f contains0=%s"
    % (xi95["xi"], xi95["ci90"][0], xi95["ci90"][1], h95, contains0_95))
log("  global tests: LN p_bonf=%.4f (%s) ; H0p p_bonf=%.4f (%s) ; drop-max robust LN/SP: %s/%s"
    % (glob["p_bonf"], "SIG" if sig_global else "ns", glob_sp["p_bonf"],
       "SIG" if sig_sp else "ns", cond_d, cond_d_sp))
log("  stratified consistency: %s" % strat_consistent)
log("  ==> W2 VERDICT: %s  [%s]" % (verdict, sub))
log("  observed-CI scaling: h90=%.3f at n=%d -> n~%.0f for h90=0.17" % (h90, n, n_need_obs))
log("  alternative width conventions: profile half-width=%.3f ; asymptotic-normal h90=1.645*sd_null=%.3f (CI=[%+.3f,%+.3f]) ; bootstrap h90=%.3f CI=[%+.3f,%+.3f]"
    % (h90_half, h90_asym, ci_asym90[0], ci_asym90[1], boot_h90, boot_ci90[0], boot_ci90[1]))

'''
src = slice_replace(src,
    "# =============================================================== verdict per pre-registration",
    "# required n: (i) null-distribution based CI narrowing",
    VERDICT)

# ---------- 9) required-n extras ----------
INS = '''# w2: honest required-n from the observed profile-CI width (non-asymptotic scaling)
RES.setdefault("required_n", {})
try:
    RES["required_n"]["w2_observed_CI90_scaling"] = dict(
        h90_current=float(h90), n_current=int(n),
        n_need_h90_0p17=float(n * (h90 / 0.17) ** 2),
        n_need_h90_0p05=float(n * (h90 / 0.05) ** 2))
    log("  w2 observed-scaling required n: h90=%.3f -> n~%.0f for 0.17 ; n~%.0f for 0.05"
        % (h90, n * (h90 / 0.17) ** 2, n * (h90 / 0.05) ** 2))
except Exception as ex:
    log("w2 required-n failed: %r" % (ex,))
RES["w2_prereg"] = dict(low_hi=35978, high_candidates=1668, target_h90=0.17, n_target=1071)

'''
assert src.count("RES[\"meta\"] = dict(runtime_s=float(time.time() - T0)") == 1
src = src.replace("RES[\"meta\"] = dict(runtime_s=float(time.time() - T0)",
                  INS + "RES[\"meta\"] = dict(runtime_s=float(time.time() - T0)")

# ---------- 10) output filenames + summary extras ----------
src = src.replace('with open(os.path.join(OUT, "data_used.json"), "w") as f:',
                  'with open(os.path.join(OUT, "data_used_w2.json"), "w") as f:')
src = src.replace('lines.append("w1 tail-index analysis  n=%d  runtime %.0fs" % (n, time.time() - T0))',
                  'lines.append("w2 tail-index analysis  n=%d  runtime %.0fs" % (n, time.time() - T0))')
SUM = '''lines.append("")
lines.append("=== w2: N-mixing control (low N<=35978 vs high N>35978) ===")
nm = RES["nmixing"]
lines.append("  low n=%d mean=%.4f sd=%.4f ; high n=%d mean=%.4f sd=%.4f ; diff=%+.4f (perm p2=%.3f)"
             % (nm["low"]["n"], nm["low"]["mean"], nm["low"]["sd"], nm["high"]["n"],
                nm["high"]["mean"], nm["high"]["sd"], nm["mean_diff"], nm["mean_diff_p2"]))
lines.append("  KS D=%.4f p_asym=%.3f p_perm=%.3f ; slope vs logN all=%+.4f+-%.4f (p=%.3f)"
             % (nm["ks_D"], nm["ks_p_asym"], nm["ks_p_perm"],
                nm["pooled_slope"], nm["pooled_slope_se"], nm["pooled_slope_p"]))
lines.append("  mixing-sim bias on pooled xi(q90): %+.3f (fitted slope) / %+.3f (w1 slope)"
             % (RES["nmix_sim"]["bias_fitted_minus_nodrift"], RES["nmix_sim"]["bias_w1_minus_nodrift"]))
lines.append("=== w2: pooled vs stratified tail index (q90/q95, 90% profile CI) ===")
st = RES["stratified"]
for kk in ("low_q90", "high_q90", "adj_q90", "blkcenter_q90", "strcenter_q90", "meta_combined_q90"):
    e = st[kk]
    lines.append("  %-18s xi=%+.3f CI90=[%+.3f,%+.3f]" % (kk, e["xi"], e["ci90"][0], e["ci90"][1]))
lines.append("  consistency inconsistent=%s" % st["consistency"]["inconsistent"])
vd = RES["verdict"]
lines.append("=== w2 VERDICT: %s [%s]" % (vd["verdict"], vd["subclass"]))
lines.append("  h90(q90)=%.3f contains0=%s ; h90(q95)=%.3f contains0=%s ; need n~%.0f for h90=0.17"
             % (vd["h90_q90"], vd["contains0_q90"], vd["h95_q95"], vd["contains0_q95"],
                vd["n_need_h90_0p17_observed_scaling"]))
lines.append("  width conventions: profile-max-side h90=%.3f | profile half-width=%.3f | asymptotic-normal h90=%.3f | bootstrap h90=%.3f"
             % (vd["h90_q90"], vd["h90_halfwidth_q90"], vd["h90_asym"], vd["boot_h90"]))
lines.append("")
'''
assert src.count('open(os.path.join(OUT, "analysis_summary.txt"), "w").write("\\n".join(lines) + "\\n")') == 1
src = src.replace('open(os.path.join(OUT, "analysis_summary.txt"), "w").write("\\n".join(lines) + "\\n")',
                  SUM + 'open(os.path.join(OUT, "analysis_summary.txt"), "w").write("\\n".join(lines) + "\\n")')

out = os.path.join(ROOT, "w2", "analyze_tail2.py")
open(out, "w").write(src)
print("wrote", out, len(src), "bytes")
