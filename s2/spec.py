
"""s2/spec.py -- spectrum analysis toolkit for T_N."""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
import numpy as np

def load_h9(N, dt=0.1, T=10.0):
    fn = os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz" % (N, dt, T))
    z = np.load(fn)
    d = {k: z[k] for k in z.files}
    E = d["E"]; den = d["den"]
    M = dt*E/den
    Mh = 0.5*(M + M.conj().T)
    ev = np.linalg.eigvalsh(Mh)
    sig = np.abs(ev)[::-1]
    return dict(N=N, dt=dt, T=T, sig=sig, ev=ev, delta=float(d["delta"]), alpha=float(d["alpha"]),
                beta=float(d["beta"]), norm=float(np.abs(ev).max()), SN=float(d["SN"]))

def load_s2(N, dt=0.1, T=10.0):
    fn = os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz" % (N, dt, T))
    z = np.load(fn)
    meta = json.loads(str(z["meta"]))
    return dict(N=N, dt=dt, T=T, sig=z["sig"], ev=z["ev"], delta=meta["delta"],
                alpha=meta["alpha"], beta=meta["beta"], norm=meta["norm"], SN=meta["SN"], meta=meta)

def ranks(sig, ks=(5,10,20,50,100,200)):
    s2 = (sig**2).sum(); s1 = sig[0]
    r2 = s2/s1**2
    pr = sig.sum()**2/s2
    p = sig**2/s2
    p = p[p>0]
    H = -(p*np.log(p)).sum()
    out = dict(r2=float(r2), PR=float(pr), expH=float(math.exp(H)))
    for k in ks:
        sk = sig[:k]
        out["PR%d"%k] = float(sk.sum()**2/(sk**2).sum())
        out["r2_%d"%k] = float((sk**2).sum()/sk[0]**2)
    return out

def local_theta(sig, ks):
    out = {}
    for k in ks:
        if k+1 <= len(sig) and sig[k-1]>0 and sig[k]>0:
            out[k] = float(math.log(sig[k-1]/sig[k])/math.log((k+1)/k))
    return out

def fit_power(sig, k1, k2, offset=0.0):
    k = np.arange(k1, k2+1).astype(float)
    y = np.log(np.asarray(sig)[k1-1:k2])
    x = np.log(k+offset)
    A = np.vstack([np.ones_like(x), x]).T
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    pred = A@coef
    ss_res = ((y-pred)**2).sum(); ss_tot = ((y-y.mean())**2).sum()
    return dict(c=float(coef[0]), theta=float(-coef[1]), R2=float(1-ss_res/ss_tot),
                rms=float(np.sqrt(((y-pred)**2).mean())))
