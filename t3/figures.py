"""t3/figures.py -- SVG figures for t3 (no matplotlib in this venv; hand-rolled SVG).
Writes t3/fig1_main.svg, t3/fig2_evt.svg, t3/fig3_risk.svg
Reads t3/out/extremal.json and t3/out/sup_compare.json.
"""
import os, json, math
import numpy as np

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "t3", "out")
E = json.load(open(os.path.join(OUT, "extremal.json")))
P = json.load(open(os.path.join(OUT, "sup_compare.json")))

class SVG:
    def __init__(self, w, h, bg="#ffffff"):
        self.w, self.h = w, h
        self.parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (w, h, w, h),
                      '<rect width="100%" height="100%" fill="'+bg+'"/>']
    def add(self, s): self.parts.append(s)
    def line(self, x1, y1, x2, y2, color="#222", w=1.2, dash=None, op=1.0):
        d = ' stroke-dasharray="%s"' % dash if dash else ''
        self.add('<line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
                 % (x1, y1, x2, y2, color, w, op, d))
    def poly(self, pts, color="#c00", w=1.6, dash=None, fill="none", op=1.0, closed=False):
        if not pts: return
        d = ' stroke-dasharray="%s"' % dash if dash else ''
        pl = " ".join("%.2f,%.2f" % (x, y) for x, y in pts)
        tag = "polygon" if closed else "polyline"
        self.add('<%s points="%s" fill="%s" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
                 % (tag, pl, fill, color, w, op, d))
    def circle(self, x, y, r, fill="#c00", stroke="none", sw=0.0, op=1.0):
        self.add('<circle cx="%.2f" cy="%.2f" r="%.2f" fill="%s" stroke="%s" stroke-width="%.1f" opacity="%.2f"/>'
                 % (x, y, r, fill, stroke, sw, op))
    def text(self, x, y, s, size=11, color="#222", anchor="start", weight="normal", rot=0):
        tr = ' transform="rotate(%d %.2f %.2f)"' % (rot, x, y) if rot else ''
        s = s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        self.add('<text x="%.2f" y="%.2f" font-family="Helvetica,Arial,sans-serif" font-size="%d" fill="%s" text-anchor="%s" font-weight="%s"%s>%s</text>'
                 % (x, y, size, color, anchor, weight, tr, s))
    def rect(self, x, y, w, h, fill="none", stroke="#999", sw=0.8, op=1.0, dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ''
        self.add('<rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="%s" stroke="%s" stroke-width="%.2f" opacity="%.2f"%s/>'
                 % (x, y, w, h, fill, stroke, sw, op, d))
    def save(self, path):
        self.parts.append("</svg>")
        open(path, "w").write("\n".join(self.parts))
        print("wrote", path)

class LogX:
    def __init__(self, x0, x1, xmin, xmax):
        self.x0, self.x1, self.a, self.b = x0, x1, math.log10(xmin), math.log10(xmax)
    def __call__(self, x): return self.x0 + (math.log10(max(x, 1e-30)) - self.a) / (self.b - self.a) * (self.x1 - self.x0)
class LinY:
    def __init__(self, y1, y0, ymin, ymax):
        self.y1, self.y0, self.c, self.d = y1, y0, ymin, ymax
    def __call__(self, y): return self.y1 - (y - self.c) / (self.d - self.c) * (self.y1 - self.y0)

def axes(f, sx, sy, xticks, yticks, xlabel, ylabel, xlog=True, title="", plotbox=None,
         xmin=None, xmax=None, ymin=None, ymax=None, grid=True, fs=11):
    x0, y0, x1, y1 = plotbox
    f.rect(x0, y0, x1 - x0, y1 - y0, fill="#ffffff", stroke="#333", sw=1.0)
    for xt in xticks:
        X = sx(xt)
        if xmin is not None and not (xmin <= xt <= xmax): continue
        f.line(X, y1, X, y1 + 4, "#333", 1.0)
        f.text(X, y1 + 15, "%g" % xt, size=fs - 1, anchor="middle")
        if grid: f.line(X, y0, X, y1, "#eeeeee", 0.8, op=0.9)
    for yt in yticks:
        Y = sy(yt)
        if ymin is not None and not (ymin <= yt <= ymax): continue
        f.line(x0 - 4, Y, x0, Y, "#333", 1.0)
        f.text(x0 - 6, Y + 3.5, "%g" % yt, size=fs - 1, anchor="end")
        if grid: f.line(x0, Y, x1, Y, "#eeeeee", 0.8, op=0.9)
    f.text((x0 + x1) / 2, y1 + 34, xlabel, size=fs, anchor="middle")
    f.text(x0 - 42, (y0 + y1) / 2, ylabel, size=fs, anchor="middle", rot=-90)
    if title: f.text((x0 + x1) / 2, y0 - 8, title, size=fs + 1, anchor="middle", weight="bold")
    return x0, y0, x1, y1

# ============================================================ FIG 1: main comparison
f = SVG(1080, 620)
sx = LogX(95, 1010, 3e3, 3e8)
sy = LinY(505, 70, 1.0, 27.0)
box = (95, 70, 1010, 505)
xt = [3e3, 1e4, 1e5, 1e6, 1e7, 1e8]
yt = [1, 2, 5, 10, 20]
axes(f, sx, sy, xt, yt, "N  (log scale)", "c̄ = ‖T_N‖/δ_N   and   Θ(η_N)   (log scale)", title="", plotbox=box)
# use log y? we used linear y 1..27. Actually better log-y; redo with log y:
def LogY(y1, y0, ymin, ymax):
    class _L:
        def __init__(self): self.y1, self.y0, self.a, self.b = y1, y0, math.log10(ymin), math.log10(ymax)
        def __call__(self, y): return self.y1 - (math.log10(max(y, 1e-30)) - self.a) / (self.b - self.a) * (self.y1 - self.y0)
    return _L()
f = SVG(1080, 620)
sx = LogX(95, 1010, 3e3, 3e8)
sy = LogY(505, 70, 0.9, 30.0)
box = (95, 70, 1010, 505)
xt = [3e3, 1e4, 1e5, 1e6, 1e7, 1e8]
yt = [1, 1.5, 2, 3, 5, 10, 20, 30]
axes(f, sx, sy, xt, yt, "N  (log scale)", "c̄  and  Θ(η_N)   (log scale)", title="", plotbox=box)
# shaded paper domain N>e^10
x_e10 = sx(22026.4658)
f.rect(x_e10, 70, 1010 - x_e10, 435, fill="#e8f0ff", stroke="none", op=0.7)
# horizontal reference lines
f.line(95, sy(2 / math.sqrt(3)), 1010, sy(2 / math.sqrt(3)), "#888888", 1.2, dash="5,4")
f.text(100, sy(2 / math.sqrt(3)) - 5, "Θ_floor = 2/√3 = 1.1547  (η=1/4)", size=10, color="#555")
f.line(95, sy(1.1962), 1010, sy(1.1962), "#bbbbbb", 1.0, dash="2,3")
f.text(100, sy(1.1962) - 5, "2p median 1.196", size=9.5, color="#777")
# scatter data
raw = E["data"]["raw"]  # (N, c, S, dt)
S2P = 2 * 0.6601618158468696
for nv, cv, sv, dtv in raw:
    is2p = abs(sv - S2P) < 1.5e-3
    f.circle(sx(nv), sy(cv), 3.0 if is2p else 2.3,
             fill="#1a3a7a" if is2p else "#9aa8c0", stroke="none", op=0.85)
# Theta_ll curve (from figure_data)
grid = E["figure_data"]["grid"]; th = E["figure_data"]["Theta_ll"]; eta = E["figure_data"]["eta"]
pts = [(sx(g), sy(t)) for g, t in zip(grid, th) if g <= 3e8]
f.poly(pts, color="#0055cc", w=2.2)
# mark inadmissible part separately (dashed, before N0)
N0 = 13031.1
pts_in = [(sx(g), sy(t)) for g, t in zip(grid, th) if g <= N0 * 1.0001]
f.poly(pts_in, color="#0055cc", w=2.2, dash="6,4", op=0.6)
# envelope curves: 2p lognormal (smooth, cheap formula) and all-even points
muL, sdL = 0.1754, 0.1084
def env_curve(X):
    n = max(2.0, X / (2 * math.log(max(X / 2, 3))))
    a = math.sqrt(2 * math.log(n)); bn = a
    zE = a - (math.log(math.log(n)) + math.log(4 * math.pi)) / (2 * a) + 0.5772 / a
    return math.exp(muL + sdL * zE)
xs = np.exp(np.linspace(math.log(3e3), math.log(3e8), 200))
f.poly([(sx(x), sy(env_curve(x))) for x in xs if env_curve(x) < 30], color="#e08000", w=1.8)
# all-even predictions (points)
for X in (1e5, 1e6, 1e7, 1e8):
    e = P["all_even_sup"]["%d" % X]
    f.circle(sx(X), sy(e["E"]), 5, fill="#cc2200", stroke="#ffffff", sw=1.0)
    f.circle(sx(X), sy(e["q"]["0.95"]), 3.2, fill="none", stroke="#cc2200", sw=1.4)
    f.circle(sx(X), sy(e["q"]["0.05"]), 3.2, fill="none", stroke="#cc2200", sw=1.4)
# annotations
f.text(sx(90014) - 8, sy(1.8402) - 10, "N=90014: c̄=1.840 (1.2% tail of max-null)", size=9.5, color="#111", anchor="end")
f.text(sx(13862) + 6, sy(1.752) + 16, "N=13862: ρ=c̄/Θ=1.48 (worst observed)", size=9.5, color="#111", anchor="start")
f.line(sx(N0), 70, sx(N0), 505, "#0055cc", 1.0, dash="3,3", op=0.6)
f.text(sx(N0) + 4, 88, "N0=1.30e4\n(h=loglogN first admissible)", size=9, color="#0055cc")
f.line(x_e10, 70, x_e10, 505, "#4477aa", 1.0, dash="3,3", op=0.6)
f.text(x_e10 + 4, 110, "paper domain\nN>e¹⁰=2.20e4", size=9, color="#4477aa")
f.text(sx(6.87e4) + 4, 300, "N_safe(95%)=6.9e4", size=9, color="#444")
# legend
lx, ly = 640, 100
items = [("#1a3a7a", "N=2p (controlled, min 𝔖)", "dot"), ("#9aa8c0", "other N (𝔖-mixed)", "dot"),
         ("#0055cc", "Θ(η_N), h=loglogN (solid: admissible; dashed: η>1/4)", "line"),
         ("#cc2200", "all-even-N sup c̄: E (●) and 5%/95% (○), at 1e5,1e6,1e7,1e8", "dot"),
         ("#e08000", "2p-family envelope E[sup c̄ over N≤X]", "line")]
lm = [("dot", "#1a3a7a", "N=2p (controlled, min 𝔖)"), ("dot", "#9aa8c0", "other N (𝔖-mixed)") ]
f.rect(lx - 8, ly - 14, 360, 86, fill="#ffffff", stroke="#cccccc", sw=0.8, op=0.95)
yy = ly
for col, lab, kind in items:
    if kind == "dot":
        f.circle(lx, yy - 3.5, 3.2, fill=col); f.text(lx + 10, yy, lab, size=9.5)
    else:
        f.line(lx - 6, yy - 3.5, lx + 6, yy - 3.5, col, 2.2); f.text(lx + 12, yy, lab, size=9.5)
    yy += 17
f.text(540, 32, "Fig 1 — c̄ vs N; (S) threshold Θ(η_N) for h=loglogN; predicted sup c̄", size=13, anchor="middle", weight="bold")
f.text(540, 52, "Blue shading = paper's own domain N>e^10. (S) is tightest at low N (blue curves cross first), then Θ grows far faster.",
       size=9.5, anchor="middle", color="#444")
f.save(os.path.join(ROOT, "t3", "fig1_main.svg"))

# ============================================================ FIG 2: EVT diagnostics
f = SVG(1080, 700)
# (a) histogram of log c (2p) + normal fit
ax0, ay0, ax1, ay1 = 75, 390, 470, 630
sxa = LinX = None
# data
raw = E["data"]["raw"]
m2v = [(nv, cv) for nv, cv, sv, dtv in raw if abs(sv - S2P) < 1.5e-3]
ly = np.log([cv for nv, cv in m2v])
lo, hi = float(ly.min()), float(ly.max())
hist_edges = np.linspace(lo - 0.02, hi + 0.02, 18)
cnt, _ = np.histogram(ly, bins=hist_edges)
sx_ = lambda v: ax0 + (v - hist_edges[0]) / (hist_edges[-1] - hist_edges[0]) * (ax1 - ax0)
sy_ = lambda c: ay1 - c / cnt.max() * (ay1 - ay0 - 10)
f.rect(ax0, ay0, ax1 - ax0, ay1 - ay0, fill="#ffffff", stroke="#333")
for i in range(len(cnt)):
    x0 = sx_(hist_edges[i]); x1 = sx_(hist_edges[i + 1])
    f.rect(x0 + 1, sy_(cnt[i]), x1 - x0 - 2, ay1 - sy_(cnt[i]), fill="#9ab", stroke="#557", sw=0.6)
mu2p, sd2p = 0.1784, 0.1139
xs = np.linspace(lo - 0.02, hi + 0.02, 200)
from scipy import stats as _st
dens = _st.norm.pdf(xs, mu2p, sd2p) * len(ly) * (hist_edges[1] - hist_edges[0])
f.poly([(sx_(x), sy_(d)) for x, d in zip(xs, dens)], color="#cc2200", w=1.8)
f.text(ax0 + 4, ay0 + 14, "(c) 2p: histogram of log c̄, fitted N(0.1784, 0.1139²)", size=9.5)
f.text((ax0 + ax1) / 2, ay1 + 16, "log c̄", size=10, anchor="middle")
f.text(ax0 - 10, (ay0 + ay1) / 2, "count", size=10, anchor="middle", rot=-90)
# (b) QQ
bx0, by0, bx1, by1 = 600, 390, 1000, 630
qs = np.linspace(0.02, 0.98, 40)
emp = np.quantile(ly, qs); thq = _st.norm.ppf(qs, mu2p, sd2p)
mn, mx = float(min(emp.min(), thq.min())), float(max(emp.max(), thq.max()))
sxb = lambda v: bx0 + (v - mn) / (mx - mn) * (bx1 - bx0)
syb = lambda v: by1 - (v - mn) / (mx - mn) * (by1 - by0)
f.rect(bx0, by0, bx1 - bx0, by1 - by0, fill="#ffffff", stroke="#333")
f.line(sxb(mn), syb(mn), sxb(mx), syb(mx), "#999", 1.0, dash="4,3")
f.poly([(sxb(t), syb(e)) for t, e in zip(thq, emp)], color="#1a3a7a", w=0)
for t, e in zip(thq, emp): f.circle(sxb(t), syb(e), 2.6, fill="#1a3a7a")
# mark top point
ztop = (math.log(1.8402) - mu2p) / sd2p
f.circle(sxb(float(_st.norm.ppf(0.995))), syb(float(np.quantile(ly, 0.997))), 3.2, fill="#cc2200")
f.text(bx0 + 4, by0 + 14, "(d) 2p: QQ of log c̄ vs normal (top-right = 90014)", size=9.5)
f.text((bx0 + bx1) / 2, by1 + 16, "theoretical N(μ,σ) quantiles", size=10, anchor="middle")
f.text(bx0 - 10, (by0 + by1) / 2, "empirical log c̄", size=10, anchor="middle", rot=-90)
# (c) decade bins: obs max vs predicted band
cx0, cy0, cx1, cy1 = 75, 70, 470, 310
bins = E["bins_decade"]
bw = (cx1 - cx0) / (len(bins) + 0.4)
ymin, ymax = 1.2, 2.1
syc = lambda v: cy1 - (v - ymin) / (ymax - ymin) * (cy1 - cy0)
f.rect(cx0, cy0, cx1 - cx0, cy1 - cy0, fill="#ffffff", stroke="#333")
for i, b in enumerate(bins):
    xx = cx0 + bw * (i + 0.7)
    dn = b["design_null"]
    f.line(xx, syc(dn["q05"]), xx, syc(dn["q95"]), "#cc2200", 4, op=0.35)
    f.line(xx - bw * 0.25, syc(dn["E"]), xx + bw * 0.25, syc(dn["E"]), "#cc2200", 2.2)
    f.circle(xx, syc(b["max"]), 4.2, fill="#1a3a7a")
    f.text(xx, cy1 + 14, "%.0e–%.0e" % (b["lo"], b["hi"]), size=8.5, anchor="middle")
f.text(cx0 + 4, cy0 + 14, "(a) decade bins: observed max (●) vs design-null E[max] and 5–95% band", size=9.5)
f.text((cx0 + cx1) / 2, cy1 + 28, "N bin", size=10, anchor="middle")
f.text(cx0 - 40, (cy0 + cy1) / 2, "max c̄", size=10, anchor="middle", rot=-90)
# (d) null distribution of design max with observed value
dx0, dy0, dx1, dy1 = 600, 70, 1000, 310
sim = E["test_90014"]
# reconstruct null by simulating (same params as extremal.py M_A*): a=0.2501,b=-0.2839,sig=0.1150
rng = np.random.default_rng(1)
logS = np.log([sv for nv, cv, sv, dtv in raw])
sims = 0.2501 - 0.2839 * logS[None, :] + rng.normal(0, 0.1150, size=(20000, len(logS)))
mxs = np.exp(sims.max(axis=1))
hh, ee = np.histogram(mxs, bins=60)
sxd = lambda v: dx0 + (v - ee[0]) / (ee[-1] - ee[0]) * (dx1 - dx0)
syd = lambda c: dy1 - c / hh.max() * (dy1 - dy0)
f.rect(dx0, dy0, dx1 - dx0, dy1 - dy0, fill="#ffffff", stroke="#333")
for i in range(len(hh)):
    f.rect(sxd(ee[i]) + 1, syd(hh[i]), sxd(ee[i + 1]) - sxd(ee[i]) - 2, dy1 - syd(hh[i]), fill="#9ab", stroke="#557", sw=0.5)
xobs = sxd(1.8402)
f.line(xobs, dy0, xobs, dy1, "#cc2200", 2.2)
f.text(xobs - 6, dy0 + 14, "observed 1.840", size=9, color="#cc2200", anchor="end")
f.text(dx0 + 4, dy0 + 14, "(b) null dist. of max over 288-pt design (M_A*): p(max≥1.840)=1.2%", size=9.5)
f.text((dx0 + dx1) / 2, dy1 + 16, "max c̄ under null", size=10, anchor="middle")
f.text(dx0 - 10, (dy0 + dy1) / 2, "density", size=10, anchor="middle", rot=-90)
f.text(540, 32, "Fig 2 — extreme-value diagnostics for c̄ (2p controlled family; design-consistent maxima)", size=13, anchor="middle", weight="bold")
f.save(os.path.join(ROOT, "t3", "fig2_evt.svg"))

# ============================================================ FIG 3: risk map + growth
f = SVG(1080, 620)
# (a) per-point failure probability p(N) (2p model, h=loglogN) + heavy-tail stress curve
sx = LogX(90, 620, 1.2e4, 1e9)
sy = LogY(500, 80, 1e-12, 1.0)
f.rect(90, 80, 530, 420, fill="#ffffff", stroke="#333")
for xt in [2e4, 1e5, 1e6, 1e7, 1e8, 1e9]:
    f.line(sx(xt), 500, sx(xt), 504, "#333"); f.text(sx(xt), 515, "%g" % xt, size=9, anchor="middle")
    f.line(sx(xt), 80, sx(xt), 500, "#eee", 0.8)
for yt in [1, 1e-2, 1e-4, 1e-6, 1e-9, 1e-12]:
    Y = sy(yt); f.line(86, Y, 90, Y, "#333"); f.text(84, Y + 3, "%g" % yt, size=9, anchor="end")
    f.line(90, Y, 620, Y, "#eee", 0.8)
gg = E["figure_data"]["grid"]; pf = E["figure_data"]["p_fail"]
f.poly([(sx(g), sy(max(p, 1e-12))) for g, p in zip(gg, pf) if 1.2e4 <= g <= 1e9], color="#0055cc", w=2.2)
f.text(sx(2.2e4) + 4, sy(0.2) - 6, "paper domain starts e¹⁰", size=9, color="#4477aa")
f.line(sx(2.2e4), 80, sx(2.2e4), 500, "#4477aa", 1.0, dash="3,3")
f.line(sx(6.87e4), 80, sx(6.87e4), 500, "#888", 1.0, dash="3,3")
f.text(sx(6.87e4) + 4, 92, "N_safe 95%", size=9, color="#555")
f.text(355, 68, "(a) per-point failure prob p(N)=P(c̄>Θ_N), h=loglogN  (2p LOO lognormal)", size=10, anchor="middle")
f.text(355, 535, "N", size=10, anchor="middle")
f.text(70, 290, "p(N)", size=10, anchor="middle", rot=-90)
# (b) heavy-tail stress: GPD(xi=.17) median max vs Theta
sx2 = LogX(700, 1030, 1e4, 1e8)
sy2 = LogY(500, 80, 1.0, 30.0)
f.rect(700, 80, 330, 420, fill="#ffffff", stroke="#333")
for xt in [1e4, 1e5, 1e6, 1e7, 1e8]:
    f.line(sx2(xt), 500, sx2(xt), 504, "#333"); f.text(sx2(xt), 515, "%g" % xt, size=9, anchor="middle")
    f.line(sx2(xt), 80, sx2(xt), 500, "#eee", 0.8)
for yt in [1, 2, 5, 10, 20, 30]:
    Y = sy2(yt); f.line(696, Y, 700, Y, "#333"); f.text(694, Y + 3, "%g" % yt, size=9, anchor="end")
    f.line(700, Y, 1030, Y, "#eee", 0.8)
# Theta curve
th_curve = []
for Nv in np.exp(np.linspace(math.log(1e4), math.log(1e8), 100)):
    hv = math.log(math.log(Nv)); et = hv ** 2 * math.log(Nv) ** 3 / (Nv * S2P)
    th_curve.append((Nv, 1 / (2 * math.sqrt(min(et, .25) * (1 - min(et, .25))))))
f.poly([(sx2(a), sy2(b)) for a, b in th_curve], color="#0055cc", w=2.2)
# GPD xi=.17 median
ht = P["heavy_tail_stress"]["scan"]
f.poly([(sx2(float(k)), sy2(v["gpd"]["0.5"])) for k, v in ht.items()], color="#cc2200", w=2.0)
f.poly([(sx2(float(k)), sy2(v["gpd"]["0.95"])) for k, v in ht.items()], color="#cc2200", w=1.2, dash="4,3")
f.poly([(sx2(float(k)), sy2(v["gpd"]["0.05"])) for k, v in ht.items()], color="#cc2200", w=1.2, dash="4,3")
f.text(865, 68, "(b) heavy-tail stress: GPD(ξ=0.17) predicted max vs Θ", size=10, anchor="middle")
f.text(865, 535, "N", size=10, anchor="middle")
f.text(680, 290, "max c̄ ,  Θ", size=10, anchor="middle", rot=-90)
f.rect(sx2(3e4), 80, sx2(7.3e5) - sx2(3e4), 420, fill="#ffe9e9", stroke="none", op=0.5)
f.text(sx2(1.5e5), 100, "risk window\nif ξ=0.17", size=9, color="#aa2222", anchor="middle")
f.line(708, 460, 726, 460, "#0055cc", 2.2); f.text(730, 463.5, "Θ(η_N), h=loglogN", size=9)
f.line(708, 476, 726, 476, "#cc2200", 2.2); f.text(730, 479.5, "GPD ξ=0.17: median max (solid), 5–95% (dashed)", size=9)
# legend text
f.text(540, 32, "Fig 3 — risk map: where (S) fails; growth-rate comparison; heavy-tail stress test", size=13, anchor="middle", weight="bold")
f.text(540, 52, "(a) base (lognormal) model: p(N) ≫ 1 only for N≲5e4.  (b) if the tail were GPD ξ≈0.17 (NOT significant), max would exceed Θ for 3e4≲N≲7.3e5.",
       size=9.5, anchor="middle", color="#444")
f.save(os.path.join(ROOT, "t3", "fig3_risk.svg"))
print("done")
