import math
import numpy as np
import gcalc as G

EG, EMG, TWOEG = G.EG, G.EMG, G.TWOEG
G9_0, G10_0 = G.g9_paper(), G.g10_paper()
G11, G12 = G.G11, G.G12

_U = np.concatenate([[1.0/18.0], np.geomspace(1.0/18.0, 1.0/3.0, 1500)[1:]])
_V = np.concatenate([[1.0/18.0], np.geomspace(1.0/18.0, 1.0/3.0, 600)[1:]])
_NU = 260
_U2 = np.concatenate([[1.0/18.0], np.geomspace(1.0/18.0, 1.0/3.0, _NU)[1:]])

def Fs_vec(s):
    s = np.asarray(s, dtype=float)
    out = np.where(s >= 7.0, 1.0, np.where(s <= 1.0, TWOEG, 0.0))
    m = (s > 1.0) & (s < 7.0)
    if np.any(m):
        out[m] = np.clip(G.F(s[m]), 1.0, None)
    return out

def fs_vec(s):
    s = np.asarray(s, dtype=float)
    out = np.where(s >= 6.0, 1.0, 0.0)
    m = (s > 2.0) & (s < 6.0)
    if np.any(m):
        out[m] = np.clip(G.f(s[m]), 0.0, 1.0)
    return out

def cumtrapz(y, x):
    d = 0.5*(y[1:]+y[:-1])*np.diff(x)
    return np.concatenate([[0.0], np.cumsum(d)])

_G8INT = G.g8(0.5)/8.0

def g1(al, th):  return (2.0/al)*EMG*float(fs_vec(th/al))
def g2(be, th):  return (2.0/be)*EMG*float(fs_vec(th/be))
def g3(tau, th): return 8.0*G._switch_factor(th)*math.log((1.0-tau)/tau)
def g8(th):      return 8.0*G._switch_factor(th)*_G8INT

def _g45(al, upper, th):
    idx = np.searchsorted(_U, al, side='left')
    u = np.concatenate([[al], _U[idx:]])
    u = u[u <= upper]
    if len(u) < 2:
        return 0.0
    if u[-1] < upper:
        u = np.append(u, upper)
    y = Fs_vec((th-u)/al)
    return float(cumtrapz(y, np.log(u))[-1])

def g4(al, th):     return (2.0*EMG/al)*_g45(al, 1.0/3.0, th)
def g5(al, ga, th): return (2.0*EMG/al)*_g45(al, ga, th)

def _g67(al, be, th, vlo_mode, vhi):
    us = _U2[(_U2 >= al) & (_U2 <= be)]
    if len(us) < 2:
        us = np.array([al, be])
    else:
        if us[0] > al:
            us = np.concatenate([[al], us])
        if us[-1] < be:
            us = np.append(us, be)
    vs = _V
    UU, VV = np.meshgrid(us, vs, indexing='ij')
    FF = fs_vec((th-UU-VV)/al)
    inner = np.zeros(len(us))
    for i, u in enumerate(us):
        lo = u if vlo_mode == 0 else be
        m = (vs > lo) & (vs <= vhi)
        vv = np.concatenate([[lo], vs[m]])
        if len(vv) < 2:
            continue
        if vv[-1] < vhi:
            vv = np.append(vv, vhi)
        yy = fs_vec((th-u-vv)/al)
        inner[i] = cumtrapz(yy, np.log(vv))[-1]
    return float(cumtrapz(inner, np.log(us))[-1])

def g6(al, be, th):      return (2.0*EMG/al)*_g67(al, be, th, 0, be)
def g7(al, be, ga, th):  return (2.0*EMG/al)*_g67(al, be, th, 1, ga)

def constants_fast(al, be, ga, tau, th, scen='H2'):
    d = {}
    d['g1'] = g1(al, th); d['g2'] = g2(be, th); d['g3'] = g3(tau, th)
    d['g4'] = g4(al, th); d['g5'] = g5(al, ga, th)
    d['g6'] = g6(al, be, th); d['g7'] = g7(al, be, ga, th); d['g8'] = g8(th)
    kap = 1.0 if scen == 'H1' else G._switch_factor(th)
    d['g9'] = kap*G9_0; d['g10'] = kap*G10_0; d['g11'] = G11; d['g12'] = G12
    C = (3*d['g1']+d['g2']-d['g4']-d['g5']+d['g6']+d['g7']
         -2*d['g8']-d['g9']-d['g10']-d['g11']-d['g12'])
    d['C_struct'] = C
    d['budget'] = C - 4.0*d['g3']
    return d

if __name__ == "__main__":
    import time
    print("g9_0=%.6f g10_0=%.6f" % (G9_0, G10_0))
    al, be, ga, tau, th = 4/53., 4/33., 3/11., 9/19., 0.5
    ref = G.constants(al, be, ga, tau, th)
    ff = constants_fast(al, be, ga, tau, th)
    for k in ['g1','g2','g3','g4','g5','g6','g7','g8','g9','g10','g11','g12','C_struct','budget']:
        print("  %-8s fast %12.6f  accurate %12.6f  diff %+9.2e" % (k, ff[k], ref[k], ff[k]-ref[k]))
    t0=time.time()
    for th in np.linspace(0.5,1.0,20):
        constants_fast(al,be,ga,tau,th)
    print("per eval %.4f s" % ((time.time()-t0)/20))
