
"""rig/s3/scan2.py -- extended scan: near-flat (Fourier-mode) test functions and line phases."""
import sys, os, json, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT,'rig','s3')
Z = np.load(os.path.join(OUT,'op.npz'))
MT,MP,MD,MK = Z['MT'],Z['MP'],Z['MD'],Z['MK']; ts=Z['ts']; dt=float(Z['dt']); M=len(ts)
def ray(v):
    nv=float(np.vdot(v,v).real)
    return dict(ray=float(np.vdot(v,MT@v).real/nv),P=float(np.vdot(v,MP@v).real/nv),
                D=float(np.vdot(v,MD@v).real/nv),K=float(np.vdot(v,MK@v).real/nv),nrm2=nv)
res={'fourier':[], 'gauss_ext':[]}
print('== flat-envelope Fourier modes h=[e^{i xi t}, s*e^{i xi t}], s=+1/-1 ==', flush=True)
print('   xi   s=+1: R        P        D        K  |  s=-1: R', flush=True)
for xi in np.arange(0,30.5,1.0):
    g = np.exp(1j*xi*ts)
    for sgn in (+1.0,-1.0):
        v = np.concatenate([g, sgn*g]); d=ray(v); d.update(xi=float(xi),sgn=sgn); res['fourier'].append(d)
        if sgn>0: a=d
        else: b=d
    print(f'{xi:5.1f}  {a["ray"]:+.4f}  {a["P"]:8.4f} {a["D"]:8.4f} {a["K"]:+8.4f}  |  {b["ray"]:+.4f}', flush=True)
print('\n== extended modulated Gaussians (w up to 10) ==', flush=True)
best=None
print('       '+''.join(f'  w={w:<6.1f}' for w in (1.0,2.0,3.0,5.0,8.0,12.0)), flush=True)
for xi in (0.0,2.0,4.0,6.0,8.0,10.0,12.0,14.0,16.0,20.0):
    row=[]
    for w in (1.0,2.0,3.0,5.0,8.0,12.0):
        g=np.exp(-(ts/w)**2+1j*xi*ts); v=np.concatenate([g,g]); d=ray(v); d.update(xi=xi,w=w)
        res['gauss_ext'].append(d); row.append(d['ray'])
        if best is None or d['ray']>best['ray']: best=d
    print(f'xi={xi:5.1f}  '+'  '.join(f'{r:+.4f} ' for r in row), flush=True)
print('best ext gauss:', json.dumps({k:best[k] for k in ('xi','w','ray','P','D','K')}), flush=True)
json.dump(res, open(os.path.join(OUT,'scan2.json'),'w'), indent=1)
print('SAVED', flush=True)
