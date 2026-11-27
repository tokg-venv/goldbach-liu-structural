"""u2/figures.py -- hand-rolled SVG figures for task-72 (no matplotlib in venv).
fig_tail.svg : (a) Hill plot  (b) GPD threshold sensitivity  (c) calibrated null  (d) power curves
fig_pred.svg : two-scenario sup cbar vs Theta(N) on log axes
"""
import os, sys, json, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "u2", "out")
R = json.load(open(os.path.join(OUT, "tail_power.json")))
A = json.load(open(os.path.join(OUT, "addendum.json")))
rng = np.random.default_rng(7)

# ---------------- tiny SVG canvas helpers ----------------
class SVG:
    def __init__(s, w, h):
        s.w = w; s.h = h; s.items = []
    def add(s, t): s.items.append(t)
    def line(s, x1, y1, x2, y2, stroke="#333", w=1, dash=None, op=1.0):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        s.add('<line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
              % (x1, y1, x2, y2, stroke, w, op, d))
    def poly(s, xs, ys, stroke="#333", w=1.5, fill="none", op=1.0, dash=None):
        pts = " ".join("%.2f,%.2f" % (x, y) for x, y in zip(xs, ys) if np.isfinite(x) and np.isfinite(y))
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        s.add('<polyline points="%s" fill="%s" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
              % (pts, fill, stroke, w, op, d))
    def circ(s, x, y, r=2.5, fill="#c33", stroke="none", op=1.0):
        s.add('<circle cx="%.2f" cy="%.2f" r="%.2f" fill="%s" stroke="%s" opacity="%.2f"/>' % (x, y, r, fill, stroke, op))
    def rect(s, x, y, w, h, fill="#eee", stroke="none", op=1.0):
        s.add('<rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="%s" stroke="%s" opacity="%.2f"/>' % (x, y, w, h, fill, stroke, op))
    def text(s, x, y, t, size=11, anchor="start", fill="#222", rot=0):
        tr = ' transform="rotate(%d %.2f %.2f)"' % (rot, x, y) if rot else ""
        s.add('<text x="%.2f" y="%.2f" font-family="Helvetica,Arial" font-size="%d" text-anchor="%s" fill="%s"%s>%s</text>'
              % (x, y, size, anchor, fill, tr, t))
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
        if s.xlog: x = math.log10(x); lo = math.log10(s.xlo); hi = math.log10(s.xhi)
        else: lo, hi = s.xlo, s.xhi
        return s.x0 + (x - lo) / (hi - lo) * s.w
    def Y(s, y):
        if s.ylog: y = math.log10(y); lo = math.log10(s.ylo); hi = math.log10(s.yhi)
        else: lo, hi = s.ylo, s.yhi
        return s.y0 + s.h - (y - lo) / (hi - lo) * s.h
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

# ---------------- (a) Hill plot ----------------
svg = SVG(760, 620)
ax = Ax(60, 40, 300, 230, 5, 80, -0.25, 0.75)
ax.frame(svg, "k (upper order statistics)", "Hill xi_hat(k)", xticks=[10, 20, 40, 60, 80], yticks=[-0.2, 0, 0.2, 0.4, 0.6], yfmt="%.1f")
for name, col, lab in (("2p_logc", "#1f5fa8", "2p family (n=147)"), ("z_res_all", "#c05020", "all residuals (n=292)")):
    h = R["hill"].get(name)
    if not h: continue
    ks = np.array(h["k"], float); xs = np.array(h["xi"], float)
    keepk = ks <= 80
    ks, xs = ks[keepk], xs[keepk]
    svg.poly([ax.X(k) for k in ks], [ax.Y(v) for v in xs], stroke=col, w=1.8)
    # CI band +-1.96 xi/sqrt(k)
    lo = xs - 1.96 * np.abs(xs) / np.sqrt(ks); hi = xs + 1.96 * np.abs(xs) / np.sqrt(ks)
    svg.poly([ax.X(k) for k in ks], [ax.Y(v) for v in lo], stroke=col, w=0.7, dash="2,3", op=0.7)
    svg.poly([ax.X(k) for k in ks], [ax.Y(v) for v in hi], stroke=col, w=0.7, dash="2,3", op=0.7)
    svg.line(ax.X(5), ax.Y(0), ax.X(80), ax.Y(0), stroke="#999", w=0.8, dash="4,4")
    svg.text(ax.X(62), ax.Y(xs[-1]) + (-12 if name == "z_res_all" else 14), lab, 10, "middle", col)
svg.text(210, 20, "(a) Hill plot of y = log cbar  (dashed: +-1.96 xi/sqrt(k))", 11, "middle")

# ---------------- (b) threshold sensitivity ----------------
ax2 = Ax(60, 350, 300, 230, 6, 80, -0.65, 0.65)
ax2.frame(svg, "number of exceedances n_u", "GPD xi_hat (95% CI)", xticks=[10, 20, 40, 60, 80], yticks=[-0.4, -0.2, 0, 0.2, 0.4, 0.6], yfmt="%.1f")
svg.line(ax2.X(6), ax2.Y(0), ax2.X(80), ax2.Y(0), stroke="#999", w=0.8, dash="4,4")
for name, col, dx in (("2p_logc", "#1f5fa8", -4), ("z_res_all", "#c05020", 4)):
    rows = R["gpd_threshold"].get(name, [])
    if not rows: continue
    pts_x = [ax2.X(r["n_u"]) + dx for r in rows]; pts_y = [ax2.Y(r["xi"]) for r in rows]
    lo = [ax2.Y(r["ci95"][0]) for r in rows]; hi = [ax2.Y(r["ci95"][1]) for r in rows]
    svg.poly(pts_x, pts_y, stroke=col, w=1.8)
    for i in range(len(rows)):
        svg.line(pts_x[i], lo[i], pts_x[i], hi[i], stroke=col, w=1.0, op=0.7)
        svg.circ(pts_x[i], pts_y[i], 2.6, fill=col)
svg.text(205, 330, "(b) GPD threshold sensitivity (95% profile CI)", 11, "middle")

# ---------------- (c) null distribution of xi_hat (from simulated H0, summary bands) ----------------
ax3 = Ax(440, 40, 290, 230, 100, 22000, -0.6, 0.6, xlog=True)
ax3.frame(svg, "total n", "H0 distribution of xi_hat(q90)", xticks=[150, 600, 2400, 9600, 22000], yticks=[-0.6, -0.4, -0.2, 0, 0.2, 0.4, 0.6], xfmt="%.0f", yfmt="%.1f")
svg.line(ax3.X(100), ax3.Y(0), ax3.X(22000), ax3.Y(0), stroke="#999", w=0.8, dash="4,4")
pw0 = R["power"]
for p in pw0:
    n = p["n"]; h = p["H0"]
    lo, hi, mu = h["xi_q05"], h["xi_q95"], h["xi_mean"]
    svg.line(ax3.X(n), ax3.Y(lo), ax3.X(n), ax3.Y(hi), stroke="#7aa6d6", w=6, op=0.55)
    svg.circ(ax3.X(n), ax3.Y(mu), 2.8, "#1f5fa8")
svg.line(ax3.X(100), ax3.Y(0.166), ax3.X(22000), ax3.Y(0.166), stroke="#c33", w=1.1)
svg.text(ax3.X(150) + 2, ax3.Y(0.166) - 5, "observed 2p  xi=0.17 (n=147)", 9, "start", "#c33")
svg.line(ax3.X(100), ax3.Y(0.368), ax3.X(22000), ax3.Y(0.368), stroke="#c33", w=1.1, dash="4,3")
svg.text(ax3.X(150) + 2, ax3.Y(0.368) + 12, "observed residuals xi=0.37 (n=292)", 9, "start", "#c33")
svg.text(585, 20, "(c) simulated lognormal null of xi_hat: 5-95% band + mean", 10, "middle")

# ---------------- (d) power curves ----------------
ax4 = Ax(440, 350, 290, 230, 100, 22000, 0, 1.02, xlog=True)
ax4.frame(svg, "total sample size n (log)", "power", xticks=[150, 600, 2400, 9600], yticks=[0, 0.2, 0.4, 0.6, 0.8, 1.0], xfmt="%.0f", yfmt="%.1f")
pw = R["power"]
ns = np.array([p["n"] for p in pw], float)
for key, col, lab in (("xi", "#1f5fa8", "xi test"), ("LR", "#888888", "LR(xi=0)"), ("hill", "#2a8a4a", "Hill")):
    vals = np.array([p["power"][key] for p in pw], float)
    svg.poly([ax4.X(n) for n in ns], [ax4.Y(v) for v in vals], stroke=col, w=1.8)
svg.line(ax4.X(100), ax4.Y(0.8), ax4.X(22000), ax4.Y(0.8), stroke="#c33", w=0.9, dash="4,4")
svg.line(ax4.X(689), ax4.Y(0), ax4.X(689), ax4.Y(1.0), stroke="#1f5fa8", w=0.8, dash="2,3")
svg.text(ax4.X(689) + 4, ax4.Y(0.1), "n~690", 9)
svg.text(ax4.X(22000) - 6, ax4.Y(0.84), "80%", 9, "end", "#c33")
svg.text(ax4.X(19000), ax4.Y(0.30), "LR", 9, "end", "#666")
svg.text(ax4.X(1500), ax4.Y(0.94), "xi", 9, "start", "#1f5fa8")
svg.text(585, 330, "(d) power vs n (H1: spliced GPD xi=0.17 at q90)", 11, "middle")
svg.save(os.path.join(ROOT, "u2", "fig_tail.svg"))

# ---------------- fig 2: predictions ----------------
svg2 = SVG(760, 460)
axp = Ax(80, 40, 620, 340, 5e5, 3e9, 0.7, 2e3, xlog=True, ylog=True)
axp.frame(svg2, "N (log scale)", "sup cbar / Theta", xticks=[1e6, 1e7, 1e8, 1e9], yticks=[1, 2, 5, 10, 20, 50, 100, 500], xfmt="%.0e", yfmt="%g")
pred = R["predict"]
Xs = [1e6, 1e7, 1e8, 1e9]
# Theta curve
nn = np.exp(np.linspace(math.log(5e5), math.log(3e9), 200))
def theta(NN, S=2 * 0.6601618158468696):
    h = math.log(max(math.log(NN), math.e))
    eta = min(h * h * math.log(NN) ** 3 / (NN * S), 0.25)
    return 1.0 / (2 * math.sqrt(eta * (1 - eta)))
svg2.poly([axp.X(v) for v in nn], [axp.Y(theta(v)) for v in nn], stroke="#1f5fa8", w=2.2)
# lognormal scenario (E and 5-95 band)
svg2.poly([axp.X(X) for X in Xs], [axp.Y(pred[str(int(X))]["lognorm"]["E"]) for X in Xs], stroke="#e08a20", w=2.4)
svg2.poly([axp.X(X) for X in Xs], [axp.Y(pred[str(int(X))]["lognorm"]["q95"]) for X in Xs], stroke="#e08a20", w=1.0, dash="3,3")
for X in Xs:
    p = pred[str(int(X))]
    svg2.circ(axp.X(X), axp.Y(p["gpd017"]["q50"]), 4.0, "#c03030")
    svg2.circ(axp.X(X), axp.Y(p["gpd017"]["q95"]), 3.0, "none", "#c03030")
    svg2.line(axp.X(X), axp.Y(p["gpd017"]["q05"]), axp.X(X), axp.Y(p["gpd017"]["q95"]), stroke="#c03030", w=1.0, op=0.8)
for X in Xs:
    p = pred[str(int(X))]
    svg2.text(axp.X(X), axp.Y(p["lognorm"]["E"]) + 16, "%.2f" % p["lognorm"]["E"], 9, "middle", "#b06a10")
    svg2.text(axp.X(X) + 8, axp.Y(p["gpd017"]["q50"]) - 6, "%.0f" % p["gpd017"]["q50"], 9, "start", "#a02020")
    svg2.text(axp.X(X), axp.Y(theta(X)) - 8, "%.1f" % theta(X), 9, "middle", "#1f5fa8")
svg2.text(axp.X(3.5e8), axp.Y(20.6), "Theta(N), h=loglog (2p family)", 11, "start", "#1f5fa8")
svg2.text(axp.X(2.2e6), axp.Y(1.78), "lognormal scenario: E[sup cbar]", 11, "start", "#b06a10")
svg2.text(axp.X(2.5e6), axp.Y(160), "GPD xi=0.17 scenario: median + 5-95%", 11, "start", "#a02020")
svg2.text(380, 20, "sup cbar under the two tail scenarios vs (S)-threshold Theta(N)", 12, "middle")
svg2.text(390, 440, "filled red: median sup; bar: 5-95%; open circle: 95%; orange: lognormal E and q95; blue: Theta (h=log log N, S=2C2)", 9, "middle", "#555")
svg2.save(os.path.join(ROOT, "u2", "fig_pred.svg"))
