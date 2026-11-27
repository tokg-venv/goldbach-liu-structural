
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS=[2986,4006,10006,14002,22054,30030]; OUT=os.path.join(ROOT,"s4","data")
def gauss(x,r,s):
    w=np.exp(-0.5*((x[None,:]-x[:,None])/s)**2); w/=w.sum(1,keepdims=True); return w@r
E={}
for N in NS:
    e=np.load(os.path.join(OUT,"eig_N%d.npz"%N)); xi=e['xi']; v=e['v1']
    y=-xi; o=np.argsort(y); y=y[o]; r=np.abs(v)**2; r=r/r.sum(); r=r[o]; m=y>0
    yy=y[m]; rr=r[m]; rr=rr/rr.sum(); ee=gauss(yy,rr,1.5); E[N]=(yy-math.log(N), ee/ee.sum())
print("=== integrated tau-envelope (trapezoid on smoothed curve), bins of 1.0 ===")
tb=np.arange(-7.0,7.01,1.0)
print("tau_lo  "+"".join("%8.1f"%x for x in tb[:-1]))
T={}
for N in NS:
    u,e=E[N]; vals=[]
    for k in range(len(tb)-1):
        msk=(u>=tb[k])&(u<tb[k+1]); uu=u[msk]; ee=e[msk]
        vals.append(float(np.trapezoid(ee,uu)) if len(uu)>2 else 0.0)
    vals=np.array(vals); vals=vals/vals.sum(); T[N]=vals.tolist()
    print("N=%5d "%N+"".join("%8.3f"%x for x in vals))
Mm=np.array([T[N] for N in NS]); print("mean   "+"".join("%8.3f"%x for x in Mm.mean(0)))
print("std    "+"".join("%8.3f"%x for x in Mm.std(0)))
# moments from integrated fine grid
print("\n=== moments on fine grid (interpolate smoothed envelope to tau grid du=0.02) ===")
mom={}
for N in NS:
    u,e=E[N]; g=np.arange(-7,7.001,0.02); q=np.interp(g,u,e,left=0,right=0); q=q/q.sum()
    m1=(q*g).sum(); m2=(q*g*g).sum()
    # mass fractions
    m_blind=float(q[g>0.405].sum())  # n>1.5N
    mom[N]=dict(center=float(m1), width=float(math.sqrt(m2-m1*m1)), m_gt_1p5N=m_blind,
                m_gt_tau0=float(q[g>0].sum()), m_gt_2N=float(q[g>math.log(2)].sum()))
    print("  N=%5d <tau>=%+.2f width=%.2f  mass(tau>0)=%.3f  mass(n>1.5N)=%.3f  mass(n>2N)=%.3f"%(
        N, m1, mom[N]['width'], mom[N]['m_gt_tau0'], m_blind, mom[N]['m_gt_2N']))
c=np.array([mom[N]['center'] for N in NS]); w=np.array([mom[N]['width'] for N in NS])
print("  center: mean=%+.2f std=%.2f ; width: mean=%.2f std=%.2f"%(c.mean(), c.std(), w.mean(), w.std()))
json.dump(dict(bins=tb.tolist(), table=T, moments=mom), open(os.path.join(OUT,"tau_env2.json"),"w"), indent=1)
