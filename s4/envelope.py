
"""s4/envelope.py -- two-level structure of the top-eigenvector profile: smooth envelope + speckle.
Profile lives at xi<0 (blind region u>1). Print smoothed envelopes on a common table, test speckle statistics."""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data")

def smooth_gauss(x, r, sig):
    if sig <= 0: return r.copy()
    w = np.exp(-0.5*((x[None, :]-x[:, None])/sig)**2)
    w /= w.sum(1, keepdims=True)
    return w @ r

res = {}
table = {}
for N in NS:
    d = np.load(os.path.join(OUT, "eig_N%d.npz" % N))
    xi = d['xi']; v1 = d['v1']; v2 = d['v2']; lam = d['lam']
    rho = np.abs(v1)**2; rho = rho/rho.sum()
    rs = np.abs(v1)**2 + np.abs(v2)**2; rs = rs/rs.sum()
    y = -xi
    # restrict to y>0 (blind region), sort ascending
    m = y > 0
    yy = y[m]; rr = rho[m]; rss = rs[m]
    o = np.argsort(yy); yy = yy[o]; rr = rr[o]; rss = rss[o]
    # bins of width 1 on y (interpolation-free sum)
    bins = np.arange(0, 24.5, 1.0)
    prof = []; profs = []
    for i in range(len(bins)-1):
        sel = (yy >= bins[i]) & (yy < bins[i+1])
        prof.append(float(rr[sel].sum())); profs.append(float(rss[sel].sum()))
    prof = np.array(prof); profs = np.array(profs)
    # smooth continuous versions (for envelope moments)
    sm = {}
    for sig in [0.5, 1.0, 2.0]:
        env = smooth_gauss(yy, rr, sig)
        sm[sig] = env
        # moments of envelope
        m1 = float((env*yy).sum()); m2 = float((env*yy**2).sum())
        sm[sig] = (env, m1, math.sqrt(max(m2-m1**2, 0)))
    # speckle statistics: ratio rho/env with env sigma=1.0 evaluated at modes, y in [0,16]
    env1 = sm[1.0][0]
    sel = (yy > 1.0) & (yy < 16.0) & (env1 > 1e-4)
    ratio = rr[sel]/env1[sel]
    # normalize ratio to mean 1 within selection
    ratio = ratio/np.mean(ratio)
    kurt = float(np.mean((ratio-np.mean(ratio))**4)/np.mean((ratio-np.mean(ratio))**2)**2)
    res[N] = dict(bins=bins.tolist(), prof=prof.tolist(), profs=profs.tolist(),
                  env_sig1=sm[1.0][0].tolist(), y=yy.tolist(),
                  moments={str(s): [sm[s][1], sm[s][2]] for s in [0.5,1.0,2.0]},
                  kurt=kurt, nratio=int(sel.sum()))
    print("N=%d  logN=%.3f"%(N, math.log(N)))
    print("  y-bin profile (bins 0..23):")
    print("   " + " ".join("%5.2f"%v for v in prof))
    print("  env sigma=1 moments: <y>=%.2f rms=%.2f ; sigma=2: <y>=%.2f rms=%.2f ; kurtosis(esp.1)=%.1f (exp=6, chi2_1=15)"%(
        sm[1.0][1], sm[1.0][2], sm[2.0][1], sm[2.0][2], kurt))
json.dump(res, open(os.path.join(OUT,"envelope.json"),"w"), indent=1, default=float)
print("\nsaved envelope.json")
