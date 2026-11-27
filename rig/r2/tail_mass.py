"""rig/r2/tail_mass.py -- correct two-line L^2 mass fractions of v_g (S1) and v_f inside |t|<=T.
(The frac values in rig/r/profiles.json only counted the beta-line difference; this fixes that.)
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'certify'), os.path.join(ROOT,'rig','r')]:
    if p not in sys.path: sys.path.insert(0,p)
import riesz_f as RF
import profiles as PR

N, ALPHA, BETA = 194, 0.06, 0.125
Tmax, dts = 800.0, 0.1
n = int(round(Tmax/dts)); ts = dts*np.arange(-n, n+1)
s = np.concatenate([ALPHA+1j*ts, BETA+1j*ts])

def trapezoid_cum(y):
    cum = np.concatenate([[0.0], np.cumsum(0.5*(y[1:]+y[:-1])*dts)])
    return cum

def fracs(v, targets=(20,40,80,160,320,640)):
    m = len(ts)
    p1 = np.abs(v[:m])**2; p2 = np.abs(v[m:])**2
    c1 = trapezoid_cum(p1); c2 = trapezoid_cum(p2)
    tot = c1[-1] + c2[-1]
    out = {}
    for T in targets:
        jp = int(round((Tmax+T)/dts)); jm = int(round((Tmax-T)/dts))
        out[T] = float((c1[jp]-c1[jm] + c2[jp]-c2[jm])/tot)
    return out, float(tot)

P = PR.build_profiles()
vg = PR.vg_of_s(P['S1'], s, N, ALPHA, BETA, ngl=600)
F = RF.FFun(N, 3.0, 10.0)
vf = RF.v_fun(F, s, N, ALPHA, BETA, ngl=600)
fg, tg = fracs(vg); ff, tf = fracs(vf)
print('S1 v_g: ||v_g||^2(total)=%.6f (norm2 formula %.6f)' % (tg, PR.norm2(P['S1'],N,ALPHA,BETA)))
for T in sorted(fg): print('  T=%4d  mass inside |t|<=T : v_g %.3e   v_f %.3e' % (T, fg[T], ff[T]))
json.dump(dict(vg=fg, vf=ff, tot_vg=tg, tot_vf=tf), open(os.path.join(ROOT,'rig','r2','tail_mass.json'),'w'), indent=1)
print('wrote rig/r2/tail_mass.json')
