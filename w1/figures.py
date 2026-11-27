"""w1/figures.py -- hand-rolled SVG figures from w1/out/analysis.json + data_used.json."""
import os, json, math
import numpy as np
from scipy import stats
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "w1", "out")
R = json.load(open(os.path.join(OUT, "analysis.json")))
D = json.load(open(os.path.join(OUT, "data_used.json")))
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
ax = Ax(62, 42, 322, 240, 0, 220, -0.35, 0.75)
ax.frame(svg, "k (upper order statistics)", "Hill xi_hat(k)", xticks=[10, 50, 100, 150, 200], yticks=[-0.2, 0, 0.2, 0.4, 0.6])
ks = np.array(R["hill"]["ks"], float); hv = np.array(R["hill"]["xi"], float)
sel = (ks >= 5) & (ks <= 220)
svg.poly([ax.X(k) for k in ks[sel]], [ax.Y(v) for v in hv[sel]], stroke="#1f5fa8", w=1.7)
allk = np.arange(10, 101, 5)
mm = np.array(h0["hill_mean"]); ss = np.array(h0["hill_sd"])
svg.poly([ax.X(k) for k in allk], [ax.Y(m) for m in mm], stroke="#7aa6d6", w=1.1, dash="5,3")
svg.poly([ax.X(k) for k in allk], [ax.Y(m + 1.645 * s) for m, s in zip(mm, ss)], stroke="#7aa6d6", w=0.8, dash="2,3")
svg.poly([ax.X(k) for k in allk], [ax.Y(m - 1.645 * s) for m, s in zip(mm, ss)], stroke="#7aa6d6", w=0.8, dash="2,3")
svg.line(ax.X(5), ax.Y(0), ax.X(220), ax.Y(0), stroke="#999", w=0.8, dash="4,4")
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
svg.save(os.path.join(ROOT, "w1", "fig_tail.svg"))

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
svg.save(os.path.join(ROOT, "w1", "fig_verdict.svg"))
print("figures done")
