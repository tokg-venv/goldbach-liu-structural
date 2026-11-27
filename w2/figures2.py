"""w1/figures.py -- hand-rolled SVG figures from w1/out/analysis.json + data_used.json."""
import os, json, math
import numpy as np
from scipy import stats
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "w2", "out")
R = json.load(open(os.path.join(OUT, "analysis.json")))
D = json.load(open(os.path.join(OUT, "data_used_w2.json")))
y = np.array(D["y"]); N = np.array(D["N"])

class SVG:
    def __init__(s, w, h):
        s.w = w; s.h = h; s.items = []
    def add(s, t): s.items.append(t)
    def line(s, x1, y1, x2, y2, stroke="#333", w=1, dash=None, op=1.0):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        s.add('<line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
              % (x1, y1, x2, y2, stroke, w, op, d))
    def poly(s, xs, ys, stroke="#333", w=1.5, fill="none", op=1.0, dash=None):
        pts = " ".join("%.2f,%.2f" % (x, yy) for x, yy in zip(xs, ys) if np.isfinite(x) and np.isfinite(yy))
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        s.add('<polyline points="%s" fill="%s" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
              % (pts, fill, stroke, w, op, d))
    def circ(s, x, yy, r=2.5, fill="#c33", stroke="none", op=1.0):
        s.add('<circle cx="%.2f" cy="%.2f" r="%.2f" fill="%s" stroke="%s" opacity="%.2f"/>' % (x, yy, r, fill, stroke, op))
    def rect(s, x, yy, w, h, fill="#eee", stroke="none", op=1.0):
        s.add('<rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="%s" stroke="%s" opacity="%.2f"/>' % (x, yy, w, h, fill, stroke, op))
    def text(s, x, yy, t, size=11, anchor="start", fill="#222", rot=0):
        tr = ' transform="rotate(%d %.2f %.2f)"' % (rot, x, yy) if rot else ""
        s.add('<text x="%.2f" y="%.2f" font-family="Helvetica,Arial" font-size="%d" text-anchor="%s" fill="%s"%s>%s</text>'
              % (x, yy, size, anchor, fill, tr, t))
    def save(s, path):
        head = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">'
                '<rect width="100%%" height="100%%" fill="white"/>' % (s.w, s.h, s.w, s.h))
        open(path, "w").write(head + "".join(s.items) + "</svg>")
        print("wrote", path)

class Ax:
    def __init__(s, x0, y0, w, h, xlo, xhi, ylo, yhi, xlog=False, ylog=False):
        s.x0, s.y0, s.w, s.h = x0, y0, w, h
        s.xlo, s.xhi, s.ylo, s.yhi = xlo, xhi, ylo, yhi
        s.xlog, s.ylog = xlog, ylog
    def X(s, x):
        if s.xlog: x = math.log10(max(x, 1e-300)); lo = math.log10(s.xlo); hi = math.log10(s.xhi)
        else: lo, hi = s.xlo, s.xhi
        return s.x0 + (x - lo) / (hi - lo) * s.w
    def Y(s, yy):
        if s.ylog: yy = math.log10(max(yy, 1e-300)); lo = math.log10(s.ylo); hi = math.log10(s.yhi)
        else: lo, hi = s.ylo, s.yhi
        return s.y0 + s.h - (yy - lo) / (hi - lo) * s.h
    def frame(s, svg, xlab="", ylab="", xticks=None, yticks=None, xfmt="%.0f", yfmt="%.1f"):
        svg.line(s.x0, s.y0, s.x0, s.y0 + s.h)
        svg.line(s.x0, s.y0 + s.h, s.x0 + s.w, s.y0 + s.h)
        if xticks:
            for t in xticks:
                xx = s.X(t); svg.line(xx, s.y0 + s.h, xx, s.y0 + s.h + 4)
                svg.text(xx, s.y0 + s.h + 15, xfmt % t, 10, "middle")
        if yticks:
            for t in yticks:
                yy = s.Y(t); svg.line(s.x0 - 4, yy, s.x0, yy)
                svg.text(s.x0 - 6, yy + 3, yfmt % t, 10, "end")
        svg.text(s.x0 + s.w / 2, s.y0 + s.h + 30, xlab, 11, "middle")
        svg.text(s.x0 - 34, s.y0 + s.h / 2, ylab, 11, "middle", rot=-90)

y_stats = R["y_stats"]; mu = y_stats["mean"]; sd = y_stats["sd"]; n = y_stats["n"]
QS = [r["q"] for r in R["gpd_observed"]]
obs = R["gpd_observed"]; h0 = R["h0_null"]; h0sp = R["h0sp"]

# ================= figure 1 =================
svg = SVG(800, 660)
ax = Ax(62, 42, 322, 240, 0, 340, -0.55, 0.95)
ax.frame(svg, "k (upper order statistics)", "Hill xi_hat(k)", xticks=[10, 50, 100, 200, 300], yticks=[-0.4, -0.2, 0, 0.2, 0.4, 0.6, 0.8])
ks = np.array(R["hill"]["ks"], float); hv = np.array(R["hill"]["xi"], float)
sel = (ks >= 5) & (ks <= 335)
svg.poly([ax.X(k) for k in ks[sel]], [ax.Y(v) for v in hv[sel]], stroke="#1f5fa8", w=1.7)
allk = np.arange(10, 101, 5)
mm = np.array(h0["hill_mean"]); ss = np.array(h0["hill_sd"])
svg.poly([ax.X(k) for k in allk], [ax.Y(m) for m in mm], stroke="#7aa6d6", w=1.1, dash="5,3")
svg.poly([ax.X(k) for k in allk], [ax.Y(m + 1.645 * s) for m, s in zip(mm, ss)], stroke="#7aa6d6", w=0.8, dash="2,3")
svg.poly([ax.X(k) for k in allk], [ax.Y(m - 1.645 * s) for m, s in zip(mm, ss)], stroke="#7aa6d6", w=0.8, dash="2,3")
svg.line(ax.X(5), ax.Y(0), ax.X(335), ax.Y(0), stroke="#999", w=0.8, dash="4,4")
svg.text(386, 26, "(a) Hill plot: y=log cbar (blue) vs lognormal-null mean / 5-95% band", 9, "middle")

ax2 = Ax(62, 388, 322, 240, 0.73, 0.99, -1.05, 2.1)
ax2.frame(svg, "threshold quantile q", "GPD xi_hat (95% profile CI)", xticks=[0.75, 0.80, 0.85, 0.90, 0.95], yticks=[-1.0, -0.5, 0, 0.5, 1.0, 1.5, 2.0], xfmt="%.2f", yfmt="%.1f")
svg.line(ax2.X(0.73), ax2.Y(0), ax2.X(0.99), ax2.Y(0), stroke="#999", w=0.8, dash="4,4")
qs = np.array(QS)
svg.poly([ax2.X(q) for q in qs], [ax2.Y(v) for v in h0["xi_q95"]], stroke="#e08a5a", w=1.0, dash="4,3")
svg.poly([ax2.X(q) for q in qs], [ax2.Y(v) for v in h0sp["xi_q95"]], stroke="#2a9d8f", w=1.0, dash="4,3")
for r in obs:
    x = ax2.X(r["q"])
    svg.line(x, ax2.Y(max(r["ci95"][0], -1.05)), x, ax2.Y(min(r["ci95"][1], 2.1)), stroke="#1f5fa8", w=1.0, op=0.75)
    svg.circ(x, ax2.Y(r["xi"]), 3.0, fill="#1f5fa8")
svg.text(386, 372, "(b) threshold scan; orange = LN-null q95, green = SP-null q95 (blue = observed)", 9, "middle")

ax3 = Ax(470, 42, 300, 240, -0.45, 0.85, 0, 22)
ax3.frame(svg, "y = log cbar", "count", xticks=[-0.4, -0.2, 0, 0.2, 0.4, 0.6, 0.8], yticks=[0, 5, 10, 15, 20], xfmt="%.1f", yfmt="%.0f")
counts, edges = np.histogram(y, bins=28, range=(-0.45, 0.85))
bw = edges[1] - edges[0]
for i, ct in enumerate(counts):
    if ct > 0:
        x0 = ax3.X(edges[i]); w0 = ax3.X(edges[i] + bw) - x0
        svg.rect(x0 + 0.3, ax3.Y(ct), max(w0 - 0.6, 0.5), ax3.Y(0) - ax3.Y(ct), fill="#9ec3e8", op=0.8)
xs = np.linspace(-0.45, 0.85, 240)
pdf = np.exp(-0.5 * ((xs - mu) / sd) ** 2) / (sd * math.sqrt(2 * math.pi)) * n * bw
svg.poly([ax3.X(x) for x in xs], [ax3.Y(min(p, 21.5)) for p in pdf], stroke="#c05020", w=1.6)
ymx = R["gof"]["y_max"]
svg.line(ax3.X(ymx), ax3.Y(0), ax3.X(ymx), ax3.Y(4.5), stroke="#c33", w=1.0, dash="3,3")
svg.text(ax3.X(ymx) - 4, ax3.Y(5.2), "y_max z=%.2f" % R["gof"]["z_max"], 9, "end", "#c33")
svg.text(620, 26, "(c) histogram of y = log cbar + fitted normal density", 9, "middle")

ax4 = Ax(470, 388, 300, 240, -0.2, 0.85, 3e-5, 1.5, ylog=True)
ax4.frame(svg, "u", "P(Y > u)", xticks=[0, 0.2, 0.4, 0.6, 0.8], yticks=[1e-4, 1e-3, 1e-2, 1e-1, 1], xfmt="%.1f", yfmt="%g")
us = np.linspace(-0.2, 0.85, 160)
sf = stats.norm.sf((us - mu) / sd)
svg.poly([ax4.X(u) for u in us], [ax4.Y(max(v, 3e-5)) for v in sf], stroke="#c05020", w=1.5)
u90 = h0sp["u90"]; bexp = h0sp["beta_exp"]
us2 = np.linspace(u90, 0.85, 60)
sf2 = 0.10 * np.exp(-(us2 - u90) / bexp)
svg.poly([ax4.X(u) for u in us2], [ax4.Y(max(v, 3e-5)) for v in sf2], stroke="#2a9d8f", w=1.4, dash="5,3")
ys_sorted = np.sort(y)[::-1]
emp_p = np.arange(1, len(ys_sorted) + 1) / n
svg.poly([ax4.X(u) for u in ys_sorted], [ax4.Y(max(p, 3e-5)) for p in emp_p], stroke="#333", w=0.9, op=0.8)
svg.text(620, 372, "(d) survival: empirical (black) vs lognormal (orange) vs exponential tail (green)", 8, "middle")
svg.save(os.path.join(ROOT, "w2", "fig_tail_w2.svg"))

# ================= figure 2 =================
svg = SVG(800, 660)
ax = Ax(62, 42, 322, 240, 0.73, 0.99, -0.8, 2.1)
ax.frame(svg, "threshold quantile q", "GPD xi (90% CI)", xticks=[0.75, 0.80, 0.85, 0.90, 0.95], yticks=[-0.6, -0.2, 0.2, 0.6, 1.0, 1.5, 2.0], xfmt="%.2f", yfmt="%.1f")
svg.rect(ax.X(0.73), ax.Y(0.17), ax.X(0.99) - ax.X(0.73), ax.Y(-0.17) - ax.Y(0.17), fill="#d8f0d8", op=0.7)
svg.line(ax.X(0.73), ax.Y(0), ax.X(0.99), ax.Y(0), stroke="#999", w=0.8, dash="4,4")
for r in obs:
    x = ax.X(r["q"])
    lo = max(r["ci90"][0], -0.8); hi = min(r["ci90"][1], 2.1)
    svg.line(x, ax.Y(lo), x, ax.Y(hi), stroke="#1f5fa8", w=1.3)
    svg.circ(x, ax.Y(r["xi"]), 3.2, fill="#1f5fa8")
try:
    ST = R["stratified"]
    svg.circ(ax.X(0.90), ax.Y(ST["low_q90"]["xi"]), 5.0, fill="none", stroke="#2a9d8f")
    svg.circ(ax.X(0.90), ax.Y(ST["high_q90"]["xi"]), 5.0, fill="none", stroke="#c05020")
    svg.circ(ax.X(0.90), ax.Y(ST["adj_q90"]["xi"]), 4.2, fill="none", stroke="#8a5fc0")
    svg.circ(ax.X(0.905), ax.Y(ST["meta_combined_q90"]["xi"]), 3.6, fill="none", stroke="#222")
    svg.text(ax.X(0.752), ax.Y(-0.72), "open circles at q=0.90: green low-N, red high-N, purple detrended, black meta", 7, "start", "#555")
except Exception as ex:
    print("strat overlay failed:", ex)
svg.text(386, 26, "(a) xi per threshold; green = equivalence band +-0.17", 9, "middle")

ax2 = Ax(62, 388, 322, 240, 0.0, 0.28, 0, 1.02)
ax2.frame(svg, "true xi (spliced GPD alternative)", "power at 5% level", xticks=[0.0, 0.05, 0.10, 0.15, 0.20, 0.25], yticks=[0, 0.2, 0.4, 0.6, 0.8, 1.0], xfmt="%.2f", yfmt="%.1f")
pw = R["power"]["results"]
xk = np.array([float(k) for k in pw]); order = np.argsort(xk); xk = xk[order]
curves = [("power_Gxi", "#c05020", "G_xi (LN null)"), ("power_Ghill", "#e08a5a", "G_hill (LN null)"),
           ("power_Gxi_sp", "#2a9d8f", "G_xi (SP null)"), ("power_Ghill_sp", "#7bc4b8", "G_hill (SP null)"),
           ("power_q90_xi", "#1f5fa8", "q90 xi (LN null)")]
yy = 14
for key, col, lab in curves:
    vals = np.array([pw["%.2f" % v][key] for v in xk])
    svg.poly([ax2.X(v) for v in xk], [ax2.Y(min(float(p), 1.0)) for p in vals], stroke=col, w=1.6)
    svg.text(ax2.X(0.205), ax2.Y(0.98) + yy, lab, 9, "start", col); yy += 13
svg.line(ax2.X(0.0), ax2.Y(0.8), ax2.X(0.28), ax2.Y(0.8), stroke="#bbb", w=0.7, dash="3,3")
svg.text(386, 372, "(b) power curves at the achieved n (80% line dashed)", 9, "middle")

ax3 = Ax(470, 42, 300, 240, -0.3, 3.3, -0.6, 1.2)
ax3.frame(svg, "top points dropped", "xi_hat", xticks=[0, 1, 2, 3], yticks=[-0.6, -0.2, 0.2, 0.6, 1.0], xfmt="%.0f", yfmt="%.1f")
svg.line(ax3.X(-0.3), ax3.Y(0), ax3.X(3.3), ax3.Y(0), stroke="#999", w=0.8, dash="4,4")
dt = R["drop_top"]
xs_d = np.array([float(k.replace("drop", "")) for k in dt])
v90 = [min(max(dt["drop%d" % int(v)]["xi_q90"], -0.6), 1.2) for v in xs_d]
v95 = [min(max(dt["drop%d" % int(v)]["xi_q95"], -0.6), 1.2) for v in xs_d]
svg.poly([ax3.X(v) for v in xs_d], [ax3.Y(v) for v in v90], stroke="#1f5fa8", w=1.5)
svg.poly([ax3.X(v) for v in xs_d], [ax3.Y(v) for v in v95], stroke="#2a9d8f", w=1.3, dash="4,3")
for v, a in zip(xs_d, v90): svg.circ(ax3.X(v), ax3.Y(a), 3.0, fill="#1f5fa8")
for v, a in zip(xs_d, v95): svg.circ(ax3.X(v), ax3.Y(a), 2.6, fill="#2a9d8f")
svg.text(620, 26, "(c) drop-top robustness: q90 (blue), q95 (green)", 9, "middle")

ax4 = Ax(470, 388, 300, 240, 0.73, 0.99, 0, 4.2)
ax4.frame(svg, "threshold quantile q", "-log10 calibrated p (xi test)", xticks=[0.75, 0.80, 0.85, 0.90, 0.95], yticks=[0, 1, 2, 3, 4], xfmt="%.2f", yfmt="%.0f")
svg.line(ax4.X(0.73), ax4.Y(-math.log10(0.05)), ax4.X(0.99), ax4.Y(-math.log10(0.05)), stroke="#c33", w=0.8, dash="4,3")
cal = R["calibrated"]; cal_sp = R["calibrated_sp"]
qq = np.array([e["q"] for e in cal])
val_ln = [min(max(-math.log10(max(e["p_xi_cal"], 1e-4)), 0), 4.2) for e in cal]
val_sp = [min(max(-math.log10(max(e["p_xi_cal"], 1e-4)), 0), 4.2) for e in cal_sp]
svg.poly([ax4.X(q) for q in qq], [ax4.Y(v) for v in val_ln], stroke="#c05020", w=1.5)
for q, v in zip(qq, val_ln): svg.circ(ax4.X(q), ax4.Y(v), 2.8, fill="#c05020")
svg.poly([ax4.X(q) for q in qq], [ax4.Y(v) for v in val_sp], stroke="#2a9d8f", w=1.5)
for q, v in zip(qq, val_sp): svg.circ(ax4.X(q), ax4.Y(v), 2.8, fill="#2a9d8f")
svg.text(620, 372, "(d) -log10 calibrated p: orange = LN null, green = SP null (red: p=0.05)", 9, "middle")
svg.save(os.path.join(ROOT, "w2", "fig_verdict_w2.svg"))
print("figures done")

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
