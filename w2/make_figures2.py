
"""Build w2/figures2.py from w1/figures.py (path swaps + wider Hill axis + stratified overlay
+ a new N-mixing figure)."""
import os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
src = open(os.path.join(ROOT, "w1", "figures.py")).read()

src = src.replace('OUT = os.path.join(ROOT, "w1", "out")', 'OUT = os.path.join(ROOT, "w2", "out")')
src = src.replace('D = json.load(open(os.path.join(OUT, "data_used.json")))',
                  'D = json.load(open(os.path.join(OUT, "data_used_w2.json")))')
src = src.replace('svg.save(os.path.join(ROOT, "w1", "fig_tail.svg"))',
                  'svg.save(os.path.join(ROOT, "w2", "fig_tail_w2.svg"))')
src = src.replace('svg.save(os.path.join(ROOT, "w1", "fig_verdict.svg"))',
                  'svg.save(os.path.join(ROOT, "w2", "fig_verdict_w2.svg"))')
# wider Hill panel (n is ~1100 now)
src = src.replace('ax = Ax(62, 42, 322, 240, 0, 220, -0.35, 0.75)',
                  'ax = Ax(62, 42, 322, 240, 0, 340, -0.55, 0.95)')
src = src.replace('xticks=[10, 50, 100, 150, 200], yticks=[-0.2, 0, 0.2, 0.4, 0.6]',
                  'xticks=[10, 50, 100, 200, 300], yticks=[-0.4, -0.2, 0, 0.2, 0.4, 0.6, 0.8]')
src = src.replace('sel = (ks >= 5) & (ks <= 220)', 'sel = (ks >= 5) & (ks <= 335)')
src = src.replace('svg.line(ax.X(5), ax.Y(0), ax.X(220), ax.Y(0), stroke="#999", w=0.8, dash="4,4")',
                  'svg.line(ax.X(5), ax.Y(0), ax.X(335), ax.Y(0), stroke="#999", w=0.8, dash="4,4")')
# stratified overlay in verdict figure panel (a)
old_txt = 'svg.text(386, 26, "(a) xi per threshold; green = equivalence band +-0.17", 9, "middle")'
new_txt = '''try:
    ST = R["stratified"]
    svg.circ(ax.X(0.90), ax.Y(ST["low_q90"]["xi"]), 5.0, fill="none", stroke="#2a9d8f")
    svg.circ(ax.X(0.90), ax.Y(ST["high_q90"]["xi"]), 5.0, fill="none", stroke="#c05020")
    svg.circ(ax.X(0.90), ax.Y(ST["adj_q90"]["xi"]), 4.2, fill="none", stroke="#8a5fc0")
    svg.circ(ax.X(0.905), ax.Y(ST["meta_combined_q90"]["xi"]), 3.6, fill="none", stroke="#222")
    svg.text(ax.X(0.752), ax.Y(-0.72), "open circles at q=0.90: green low-N, red high-N, purple detrended, black meta", 7, "start", "#555")
except Exception as ex:
    print("strat overlay failed:", ex)
svg.text(386, 26, "(a) xi per threshold; green = equivalence band +-0.17", 9, "middle")'''
assert src.count(old_txt) == 1
src = src.replace(old_txt, new_txt)

FIG3 = '''
# ================= figure 3: N-mixing control =================
nm = R["nmixing"]; ST = R["stratified"]
xN = np.log(N)
m_hi = N > 35978
svg = SVG(800, 660)

# (a) y vs log N, two strata + pooled regression
ax = Ax(62, 42, 322, 240, 9.98, 11.20, -0.42, 0.82)
ax.frame(svg, "log N", "y = log cbar", xticks=[10.0, 10.4, 10.8, 11.2], yticks=[-0.4, -0.2, 0, 0.2, 0.4, 0.6, 0.8], xfmt="%.1f", yfmt="%.1f")
for i in range(len(y)):
    svg.circ(ax.X(xN[i]), ax.Y(y[i]), 1.6, fill=("#1f5fa8" if not m_hi[i] else "#c05020"), op=0.55)
b = nm["pooled_slope"]; xm = float(xN.mean()); ym = float(y.mean())
svg.line(ax.X(xN.min()), ax.Y(ym + b * (xN.min() - xm)), ax.X(xN.max()), ax.Y(ym + b * (xN.max() - xm)), stroke="#333", w=1.5)
svg.text(386, 26, "(a) y vs logN: blue low-N (w1 reused), red high-N (new); line = pooled fit", 9, "middle")

# (b) ECDF by stratum
ax2 = Ax(62, 388, 322, 240, -0.45, 0.85, 0, 1.02)
ax2.frame(svg, "y", "ECDF", xticks=[-0.4, -0.2, 0, 0.2, 0.4, 0.6, 0.8], yticks=[0, 0.2, 0.4, 0.6, 0.8, 1.0], xfmt="%.1f", yfmt="%.1f")
for col, mask, lab in (("#1f5fa8", ~m_hi, "low N"), ("#c05020", m_hi, "high N")):
    ys_ = np.sort(y[mask]); ec = np.arange(1, len(ys_) + 1) / len(ys_)
    svg.poly([ax2.X(v) for v in ys_], [ax2.Y(p) for p in ec], stroke=col, w=1.5)
svg.text(386, 372, "(b) ECDF by stratum (KS D=%.3f, perm p=%.2f)" % (nm["ks_D"], nm["ks_p_perm"]), 9, "middle")

# (c) per-block q90 xi with CI
ax3 = Ax(470, 42, 300, 240, 0, 5, -0.9, 1.1)
ax3.frame(svg, "N-block (1=lowest) / strata", "q90 xi (90% CI)", xticks=[1, 2, 3, 4], yticks=[-0.8, -0.4, 0, 0.4, 0.8], xfmt="%.0f", yfmt="%.1f")
svg.line(ax3.X(0), ax3.Y(0), ax3.X(5), ax3.Y(0), stroke="#999", w=0.8, dash="4,4")
for e in ST["blocks_q90"]:
    x = ax3.X(e["block"]); lo_, hi_ = e["ci90"]
    lo_ = max(lo_, -0.9); hi_ = min(hi_, 1.1)
    svg.line(x, ax3.Y(lo_), x, ax3.Y(hi_), stroke="#1f5fa8", w=1.2)
    svg.circ(x, ax3.Y(min(max(e["xi_q90"], -0.9), 1.1)), 3.2, fill="#1f5fa8")
for j, (kk, col, xo) in enumerate((("low_q90", "#2a9d8f", 4.3), ("high_q90", "#c05020", 4.7))):
    e = ST[kk]; lo_, hi_ = e["ci90"]; lo_ = max(lo_, -0.9); hi_ = min(hi_, 1.1)
    svg.line(ax3.X(xo), ax3.Y(lo_), ax3.X(xo), ax3.Y(hi_), stroke=col, w=1.2)
    svg.circ(ax3.X(xo), ax3.Y(min(max(e["xi"], -0.9), 1.1)), 3.2, fill=col)
svg.text(620, 26, "(c) q90 xi per N-block; blue=blocks, green=low stratum, red=high stratum", 8, "middle")

# (d) N-mixing simulation summary: xi_hat under drift slopes
ax4 = Ax(470, 388, 300, 240, -0.10, 0.02, 0, 6)
ax4.frame(svg, "slope b in y = noise + b*(logN-mean)", "density (1/sd units)", xticks=[-0.10, -0.05, 0.0], yticks=[0, 2, 4, 6], xfmt="%.2f", yfmt="%.0f")
mix = R["nmix_sim"]
for nmk, col in (("nodrift", "#333"), ("fitted", "#1f5fa8"), ("w1_slope", "#c05020")):
    e = mix[nmk]
    xs = np.linspace(-0.55, 0.10, 120)
    # normal approximation density of xi_hat around its mean/sd
    dd = np.exp(-0.5 * ((xs - e["mean"]) / e["sd"]) ** 2) / (e["sd"] * math.sqrt(2 * math.pi))
    dd = dd / dd.max() * 5.0
    svg.poly([ax4.X(x) for x in xs], [ax4.Y(min(v, 5.9)) for v in dd], stroke=col, w=1.5,
             dash=("4,3" if nmk != "nodrift" else None))
svg.text(620, 372, "(d) null distribution of pooled xi(q90): black no drift, blue fitted slope, red w1 slope", 7, "middle")
svg.save(os.path.join(ROOT, "w2", "fig_nmix_w2.svg"))
print("fig3 done")
'''
src = src + FIG3
open(os.path.join(ROOT, "w2", "figures2.py"), "w").write(src)
print("wrote w2/figures2.py")
