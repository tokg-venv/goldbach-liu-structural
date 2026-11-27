
"""s4/figs.py -- minimal pure-python SVG figures for the report."""
import sys, os, math, json, itertools
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data"); FG = os.path.join(ROOT, "s4", "figs")
os.makedirs(FG, exist_ok=True)
def gauss_smooth(x, r, sig):
    w = np.exp(-0.5*((x[None, :]-x[:, None])/sig)**2); w /= w.sum(1, keepdims=True)
    return w @ r

# ---------- Fig 1: tau envelopes ----------
data = {}
for N in NS:
    e = np.load(os.path.join(OUT, "eig_N%d.npz"%N))
    xi = e['xi']; v = e['v1']; lam = e['lam']
    y = -xi; o = np.argsort(y); y=y[o]; r=np.abs(v)**2; r=r/r.sum(); r=r[o]; m=y>0
    yy=y[m]; rr=r[m]; rr=rr/rr.sum()
    ee = gauss_smooth(yy, rr, 1.5); ee/=ee.sum()
    data[N] = (yy-math.log(N), ee)
W, H = 760, 380; L, R, T, Bm = 70, 20, 30, 50
def X(t): return L + (t+6.0)/12.0*(W-L-R)
ymax = max(float(e.max()) for _,e in data.values())*1.08
def Y(v): return H-Bm - v/ymax*(H-T-Bm)
colors = ["#1f77b4","#d62728","#2ca02c","#9467bd","#ff7f0e","#17becf"]
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" font-family="Helvetica">'%(W,H)]
svg.append('<rect width="%d" height="%d" fill="white"/>'%(W,H))
for k in range(7):
    x = -6 + 2*k
    svg.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="#ddd" stroke-width="1"/>'%(X(x),T,X(x),H-Bm))
    svg.append('<text x="%.1f" y="%d" font-size="11" text-anchor="middle" fill="#555">%d</text>'%(X(x),H-Bm+16,x))
svg.append('<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="#333"/>'%(L,H-Bm,W-R,H-Bm))
svg.append('<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="#333"/>'%(L,T,L,H-Bm))
svg.append('<text x="%.1f" y="%d" font-size="12" text-anchor="middle">tau = log n - log N</text>'%((L+W-R)/2,H-12))
svg.append('<text x="16" y="%.1f" font-size="12" transform="rotate(-90 16 %.1f)" text-anchor="middle">smoothed |c(tau)|^2 density</text>'%(T+(H-T-Bm)/2, T+(H-T-Bm)/2))
for idx, N in enumerate(NS):
    u, e = data[N]
    pts = " ".join("%.1f,%.1f"%(X(t),Y(v)) for t,v in zip(u,e) if -6<=t<=6)
    svg.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="1.6" opacity="0.85"/>'%(pts, colors[idx]))
leg = "N = " + " / ".join(str(N) for N in NS)
svg.append('<text x="%d" y="%d" font-size="12">%s</text>'%(L, 18, leg))
for idx,N in enumerate(NS):
    svg.append('<rect x="%d" y="%d" width="10" height="10" fill="%s"/>'%(L+idx*74, 24, colors[idx]))
svg.append('</svg>')
open(os.path.join(FG,"fig1_tau_envelopes.svg"),"w").write("\n".join(svg))

# ---------- Fig 2: HS distance heatmap for T ----------
cj = json.load(open(os.path.join(OUT,"converge.json")))
def cell(i,j):
    if i==j: return None
    N, M = NS[i], NS[j]
    return cj['op']['T']["%d_%d"%(min(N,M),max(N,M))]['dist']
cellw, cellh = 74, 40
W2 = L + 6*cellw + R; H2 = 130 + 6*cellh
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" font-family="Helvetica">'%(W2,H2)]
svg.append('<rect width="%d" height="%d" fill="white"/>'%(W2,H2))
svg.append('<text x="%d" y="20" font-size="13">Hilbert-Schmidt distance ||Psi_T(N)-Psi_T(M)||_F with each normalised to unit Frobenius</text>'%(L))
svg.append('<text x="%d" y="38" font-size="11" fill="#555">sqrt(2)=1.414 = fully uncorrelated; unit-Frobenius matrices: 0 = identical</text>'%(L))
def col(d):
    if d is None: return "#eee"
    t = max(0.0, min(1.0, (d-1.2)/0.35))
    r = int(255*t+40); g = int(60+120*(1-t)); b = int(200*(1-t)+40)
    return "rgb(%d,%d,%d)"%(r,g,b)
for i in range(6):
    for j in range(6):
        d = cell(i,j)
        x = L + j*cellw; y = 55 + i*cellh
        svg.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" stroke="white"/>'%(x,y,cellw,cellh,col(d)))
        if d is not None:
            svg.append('<text x="%.1f" y="%.1f" font-size="11" text-anchor="middle" fill="%s">%.3f</text>'%(
                x+cellw/2, y+cellh/2+4, "white" if d>1.30 else "#222", d))
for j,N in enumerate(NS):
    svg.append('<text x="%.1f" y="%d" font-size="11" text-anchor="middle">%d</text>'%(L+j*cellw+cellw/2, 51, N))
for i,N in enumerate(NS):
    svg.append('<text x="%d" y="%.1f" font-size="11" text-anchor="end">%d</text>'%(L-6, 55+i*cellh+cellh/2+4, N))
svg.append('</svg>')
open(os.path.join(FG,"fig2_hs_distance.svg"),"w").write("\n".join(svg))
print("wrote", os.path.join(FG,"fig1_tau_envelopes.svg"), os.path.join(FG,"fig2_hs_distance.svg"))
