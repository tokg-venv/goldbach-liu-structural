
import sys, os, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
import numpy as np

fn = os.path.join(ROOT,'routeb','scan_alpha_main.json')
if os.path.exists(fn):
    data = json.load(open(fn))
else:
    data = []
data.append(dict(alpha=0.10,T=20.0,dt=0.05,N=194,M=401,n=802,norm=2.352503,normP=10.6522,meth='dense'))
data.append(dict(alpha=0.10,T=40.0,dt=0.05,N=194,M=1601,n=3202,norm=2.396644,normP=None,meth='lanczos'))

for T in sorted(set(d['T'] for d in data)):
    sub = sorted([d for d in data if d['T']==T and d['N']==194 and d.get('norm')], key=lambda d:-d['alpha'])
    if len(sub)<3: continue
    al = np.array([d['alpha'] for d in sub]); nm = np.array([d['norm'] for d in sub])
    x = np.log(1/al); y = np.log(nm)
    A = np.vstack([x, np.ones_like(x)]).T
    coef, res, rank, sv = np.linalg.lstsq(A, y, rcond=None)
    pred = A@coef
    rms = float(np.sqrt(np.mean((y-pred)**2)))
    print(f"T={T}: theta_global={-coef[0]:.4f}  intercept={coef[1]:.4f}  rms={rms:.4f}")
    for i in range(len(sub)-1):
        th = -(y[i]-y[i+1])/(x[i]-x[i+1])
        print(f"   pairwise alpha {al[i]:.3f}->{al[i+1]:.3f}: theta={th:.3f}")
    # local slope near small alpha
    i=0
    print(f"   theta(0.04-0.06)={-(y[0]-y[1])/(x[0]-x[1]):.3f}")
