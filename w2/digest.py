
"""w2/digest.py -- print a markdown digest of w2/out/analysis.json for report writing."""
import os, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
R = json.load(open(os.path.join(ROOT, "w2", "out", "analysis.json")))
F = chr(96) * 3

def p(*a): print(*a)

p("## composition"); p(F); p(json.dumps(R["composition"], indent=1)); p(F)
p("\n## y_stats"); p(F); p(json.dumps(R["y_stats"], indent=1)); p(F)
h = R["homogeneity"]
p("\n## homogeneity")
p("slope=%+.5f se=%.5f p=%.3f rho=%+.4f p=%.3f SNrel=%.2e herm=%.2e" % (
  h["slope_vs_logN"], h["slope_se"], h["slope_p"], h["spearman_rho"], h["spearman_p"],
  h["SN_rel_range"], h["herm_max"]))
p("terciles:", [(t["block"], t["n"], t["Nmin"], t["Nmax"], round(t["mean"],4), round(t["sd"],4)) for t in h["terciles"]])
p("KS pairs:", h["ks_pairs"])

nm = R["nmixing"]
p("\n## N-mixing: two subintervals")
p("low : n=%d N=[%d,%d] mean=%.4f sd=%.4f median=%.4f slope=%+.4f+-%.4f (p=%.3f)" % (
  nm["low"]["n"], nm["low"]["Nmin"], nm["low"]["Nmax"], nm["low"]["mean"], nm["low"]["sd"], nm["low"]["median"],
  nm["low"]["slope"], nm["low"]["slope_se"], nm["low"]["slope_p"]))
p("high: n=%d N=[%d,%d] mean=%.4f sd=%.4f median=%.4f slope=%+.4f+-%.4f (p=%.3f)" % (
  nm["high"]["n"], nm["high"]["Nmin"], nm["high"]["Nmax"], nm["high"]["mean"], nm["high"]["sd"], nm["high"]["median"],
  nm["high"]["slope"], nm["high"]["slope_se"], nm["high"]["slope_p"]))
p("mean diff=%+.4f perm p2=%.3f p1=%.3f ; median diff=%+.4f" % (nm["mean_diff"], nm["mean_diff_p2"], nm["mean_diff_p1"], nm["median_diff"]))
p("KS D=%.4f p_asym=%.3f p_perm=%.3f ; pooled slope=%+.4f+-%.4f (p=%.3f)" % (
  nm["ks_D"], nm["ks_p_asym"], nm["ks_p_perm"], nm["pooled_slope"], nm["pooled_slope_se"], nm["pooled_slope_p"]))
ms = R["nmix_sim"]
p("mixing sim: bias fitted=%+.3f w1=%+.3f ; nodrift mean=%+.3f sd=%.3f ; fitted mean=%+.3f ; w1 mean=%+.3f" % (
  ms["bias_fitted_minus_nodrift"], ms["bias_w1_minus_nodrift"], ms["nodrift"]["mean"], ms["nodrift"]["sd"],
  ms["fitted"]["mean"], ms["w1_slope"]["mean"]))

st = R["stratified"]
p("\n## stratified tail index (q90/q95, 90% profile CI)")
for kk in ("pooled_q90","low_q90","high_q90","adj_q90","blkcenter_q90","strcenter_q90","meta_combined_q90"):
    e = st[kk]
    p("%-18s xi=%+.3f CI90=[%+.3f,%+.3f]%s" % (kk, e["xi"], e["ci90"][0], e["ci90"][1],
      (" n=%d n_u=%d" % (e["n"], e["n_u"])) if "n" in e else ""))
p("blocks:")
for b in st["blocks_q90"]:
    p("  block%d N=[%d,%d] n=%d mean=%+.4f q90 xi=%+.3f CI90=[%+.3f,%+.3f]" % (
      b["block"], b["Nmin"], b["Nmax"], b["n"], b["mean"], b["xi_q90"], b["ci90"][0], b["ci90"][1]))
c = st["consistency"]
p("consistency inconsistent=%s pooled_xi=%+.3f pooled_h90=%.3f" % (c["inconsistent"], c["pooled_xi"], c["pooled_h90"]))
for kk, v in c["comparisons"].items():
    p("  %-18s xi=%+.3f diff=%+.3f h90=%.3f same_sign=%s flag=%s" % (
      kk, v["xi"], v["diff"], v["h90"], v["same_sign"], v["flag_partial"] or v["flag_sign"]))

p("\n## GPD 8 thresholds (observed)")
p("| q | n_u | xi | beta | CI95 | CI90 | ucb95 | LR | xi_dropmax |")
p("|---|---|---|---|---|---|---|---|---|")
for t in R["gpd_observed"]:
    p("| %.3f | %d | %+.3f | %.3f | [%+.2f,%+.2f] | [%+.2f,%+.2f] | %+.2f | %.2f | %+.3f |" % (
      t["q"], t["n_u"], t["xi"], t["beta"], t["ci95"][0], t["ci95"][1], t["ci90"][0], t["ci90"][1],
      t["ucb95"], t["LR"], t["xi_dropmax"]))

p("\n## calibrated p (LN null)")
p("| q | n_u | xi | p_xi | LR | p_LR |")
p("|---|---|---|---|---|---|")
for e in R["calibrated"]:
    p("| %.3f | %d | %+.3f | %.3f | %.2f | %.3f |" % (e["q"], e["n_u"], e["xi"], e["p_xi_cal"], e["LR"], e["p_LR_cal"]))
p("\n## calibrated p (H0p semiparametric null)")
p("| q | n_u | xi | p_xi | LR | p_LR |")
p("|---|---|---|---|---|---|")
for e in R["calibrated_sp"]:
    p("| %.3f | %d | %+.3f | %.3f | %.2f | %.3f |" % (e["q"], e["n_u"], e["xi"], e["p_xi_cal"], e["LR"], e["p_LR_cal"]))

p("\n## global max-z tests")
p("LN null: " + json.dumps(R["global_tests"]))
p("H0p null: " + json.dumps(R["global_sp"]))
p("LN null xi(q90): mean=%+.3f sd=%.3f q95=%+.3f ; H0p: mean=%+.3f sd=%.3f q95=%+.3f" % (
  R["h0_null"]["xi_mean"][4], R["h0_null"]["xi_sd"][4], R["h0_null"]["xi_q95"][4],
  R["h0sp"]["xi_mean"][4], R["h0sp"]["xi_sd"][4], R["h0sp"]["xi_q95"][4]))

p("\n## Hill plot values")
hk = [10, 15, 20, 30, 40, 50, 75, 100, 150, 200]
ks = list(R["hill"]["ks"]); xv = R["hill"]["xi"]
p(", ".join("k=%d:%.3f" % (k, xv[ks.index(k)]) for k in hk if k in ks))

p("\n## model comparison"); p(F); p(json.dumps(R["model_comparison"], indent=1)[:2500]); p(F)
p("\n## GOF / extreme point")
for k in ("ks_D","ks_p_bootstrap","shapiro_p","y_max","z_max","p_max_analytic","p_max_bootstrap"):
    p("  %s = %s" % (k, R["gof"][k]))
p("  top5:", [(t["N"], t["c"], round(t["z"],2)) for t in R["gof"]["top5"]])
p("\n## tail counts")
for t in R["tail_counts"]:
    p("  z0=%.1f thr=%.3f obs=%d exp=%.2f p=%.3f" % (t["z0"], t["thr"], t["obs"], t["exp"], t["p_poisson_upper"]))
p("\n## drop-top-k")
for k, v in R["drop_top"].items():
    p("  %s n=%d q90 xi=%+.3f p_LN=%.3f p_SP=%.3f | q95 xi=%+.3f p_LN=%.3f p_SP=%.3f" % (
      k, v["n"], v["xi_q90"], v["p_q90"], v["p_q90_sp"], v["xi_q95"], v["p_q95"], v["p_q95_sp"]))
p("\n## split by median N")
for k, v in R["split_N"].items():
    p("  %s n=%d q90 xi=%+.3f p=%.3f | q95 xi=%+.3f p=%.3f" % (
      k, v["n"], v["q90"]["xi"], v["q90"]["p"], v["q95"]["xi"], v["q95"]["p"]))
p("\n## power / MDE")
p("MDE80: " + json.dumps(R["power"]["MDE80"]))
for k, v in R["power"]["results"].items():
    p("  xi_alt=%s: LN G_xi=%.2f G_LR=%.2f G_hill=%.2f q90=%.2f | SP G_xi=%.2f G_hill=%.2f" % (
      k, v["power_Gxi"], v["power_GLR"], v["power_Ghill"], v["power_q90_xi"], v["power_Gxi_sp"], v["power_Ghill_sp"]))
p("\n## required n"); p(F); p(json.dumps(R["required_n"], indent=1)); p(F)
p("\n## verdict"); p(F); p(json.dumps(R["verdict"], indent=1)); p(F)
if "crosscheck_u2" in R: p("\n## crosscheck_u2 " + json.dumps(R["crosscheck_u2"]))
p("\n## checks"); p(F); p(json.dumps({k: {kk: vv for kk, vv in v.items() if kk != "pairs"} for k, v in R.get("checks", {}).items()}, indent=1)); p(F)
p("\n## meta " + json.dumps(R["meta"]))
