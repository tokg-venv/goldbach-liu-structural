
import sys, os, json, glob, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
HERE = os.path.join(ROOT,"h","a"); DATA=os.path.join(HERE,"data"); OUT=os.path.join(HERE,"analysis")
os.makedirs(OUT, exist_ok=True)

pts=[]
for f in glob.glob(os.path.join(DATA,"scan_*.jsonl")):
    for line in open(f):
        line=line.strip()
        if line: pts.append(json.loads(line))
# baseline6 from acceptance
acc = json.load(open(os.path.join(DATA,"acceptance.json")))
base = [dict(N=r["N"], c=r["c"], family=("2p" if r["N"]!=30030 else "composite"), T=10.0, dt=0.1, src="baseline6") for r in acc["baseline6"]]
# pre-existing sprint/C points
prev=[]
p=os.path.join(ROOT,"sprint","C","scan2p.csv")
import csv
if os.path.exists(p):
    for r in csv.DictReader(open(p)):
        prev.append(dict(N=int(r["N"]), c=float(r["c"]), family="2p", T=10.0, dt=0.1, src="sprintC"))

NEW2P=set([39994,59978,74986,90014,90026,140002,200006,300002,500014,700006,1000018])
def fam(r):
    if r["N"] in NEW2P: return "2p"
    if r["N"] in (2986,4006,10006,14002,22054,6006): return "2p"
    if r["N"] in (30030,510510,690690,570570,870870,930930): return "composite"
    if r["N"]==302642: return "2p2"
    if r["N"]==114994: return "mixed"
    return "2p" if r.get("family")=="2p" else (r.get("family") or "?")
allp=[q for q in pts if q["T"]==10.0 and q["dt"]==0.1]+base+prev
dd={}
for r in allp: dd[(r["N"],r.get("family"))]=r
allp=list(dd.values())

W,H=900,520; pad=70
xmin,xmax=3.4,6.1   # log10 N
ymin,ymax=0.6,2.0
def X(n): return pad+(math.log10(n)-xmin)/(xmax-xmin)*(W-2*pad)
def Y(c): return H-pad-(c-ymin)/(ymax-ymin)*(H-2*pad)
col={"2p":"#1f77b4","composite":"#d62728","2p2":"#2ca02c","mixed":"#9467bd"}
svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
     f'<rect width="{W}" height="{H}" fill="white"/>']
# grid
for gx in [3.5,4.0,4.5,5.0,5.5,6.0]:
    x=X(10**gx); svg.append(f'<line x1="{x:.1f}" y1="{pad}" x2="{x:.1f}" y2="{H-pad}" stroke="#e8e8e8"/>')
    svg.append(f'<text x="{x:.1f}" y="{H-pad+22}" font-size="14" text-anchor="middle" fill="#333">10^{gx:g}</text>')
for gy in [0.7,0.8,0.9,1.0,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,1.9,2.0]:
    y=Y(gy); svg.append(f'<line x1="{pad}" y1="{y:.1f}" x2="{W-pad}" y2="{y:.1f}" stroke="#f0f0f0"/>')
    svg.append(f'<text x="{pad-10}" y="{y+5:.1f}" font-size="14" text-anchor="end" fill="#333">{gy:.1f}</text>')
svg.append(f'<line x1="{pad}" y1="{H-pad}" x2="{W-pad}" y2="{H-pad}" stroke="#333"/>')
svg.append(f'<line x1="{pad}" y1="{pad}" x2="{pad}" y2="{H-pad}" stroke="#333"/>')
svg.append(f'<text x="{(W)/2}" y="{H-18}" font-size="15" text-anchor="middle" fill="#222">N (log scale)</text>')
svg.append(f'<text x="18" y="{H/2}" font-size="15" text-anchor="middle" fill="#222" transform="rotate(-90 18 {H/2})">c = ||T_N|| / delta_N</text>')
# mean lines
c2=[r["c"] for r in allp if fam(r)=="2p"]
m2=float(np.mean(c2))
svg.append(f'<line x1="{pad}" y1="{Y(m2):.1f}" x2="{W-pad}" y2="{Y(m2):.1f}" stroke="#1f77b4" stroke-dasharray="6,4" stroke-width="1.5"/>')
svg.append(f'<text x="{W-pad-6}" y="{Y(m2)-8:.1f}" font-size="13" text-anchor="end" fill="#1f77b4">2p mean c = {m2:.3f}</text>')
cc=[r["c"] for r in allp if fam(r)=="composite"]
if cc:
    mc=float(np.mean(cc))
    svg.append(f'<line x1="{pad}" y1="{Y(mc):.1f}" x2="{W-pad}" y2="{Y(mc):.1f}" stroke="#d62728" stroke-dasharray="6,4" stroke-width="1.5"/>')
    svg.append(f'<text x="{W-pad-6}" y="{Y(mc)+16:.1f}" font-size="13" text-anchor="end" fill="#d62728">composite mean c = {mc:.3f}</text>')
for r in allp:
    f_=fam(r); x=X(r["N"]); y=Y(r["c"])
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.2" fill="{col.get(f_,chr(35)+"888888")}" fill-opacity="0.85"/>')
# legend
items=[("2p (S~1.32)","#1f77b4"),("composite (S large)","#d62728"),("2p^2","#2ca02c")]
for i,(lab,cc_) in enumerate(items):
    svg.append(f'<circle cx="{pad+18}" cy="{pad+16+i*20}" r="4.2" fill="{cc_}"/>')
    svg.append(f'<text x="{pad+30}" y="{pad+21+i*20}" font-size="13" fill="#222">{lab}</text>')
svg.append("</svg>")
open(os.path.join(OUT,"plot_cbarN.svg"),"w").write("\n".join(svg))
print("wrote plot", len(allp), "points; 2p mean", m2)
