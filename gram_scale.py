
"""Scaled Gram-matrix probe: how does ||P_N|| = (2/phi) lambda_max compare with
   the trace bound (2/phi) tr G and with 1 ?"""
import numpy as np, math, json, sys, time
from hurwitz import hurwitz, hurwitz_d
from gram_probe import char_matrix

def probe(p, sigmas=(0.06, 0.125), T=30.0, dt=0.03):
    CHI, js = char_matrix(p); nch = len(js)
    av = np.arange(1, p)/p
    ts = np.arange(-T, T+1e-9, dt)
    cols = len(sigmas)*len(ts)
    U = np.zeros((nch, cols), dtype=np.complex128)
    c = 0
    for sig in sigmas:
        for t in ts:
            s = complex(0.5+sig, t)
            Z = hurwitz(s, av); Zd = hurwitz_d(s, av)
            L = (p**(-s))*(CHI @ Z)
            Lp = (p**(-s))*(CHI @ Zd) - math.log(p)*L
            U[:, c] = (Lp/L)/(1+0.5+sig+1j*t); c += 1
    G = (U*dt) @ U.conj().T
    ev = np.linalg.eigvalsh(G)[::-1].real
    d = np.diag(G).real
    off = G - np.diag(d)
    return dict(p=p, N=2*p, nch=nch, phi=p-1, tr=float(ev.sum()), lmax=float(ev[0]),
                effrank=float(ev.sum()**2/(ev**2).sum()), dmax=float(d.max()), dmean=float(d.mean()),
                offmax=float(np.abs(off).max()), offrms=float(np.sqrt((np.abs(off)**2).sum()/(nch*(nch-1)))),
                normP=float(2.0/(p-1)*ev[0]), trP=float(2.0/(p-1)*ev.sum()),
                logN=math.log(2*p))

if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1:]] or [97, 199, 293]
    out = []
    for p in ps:
        t0 = time.time(); r = probe(p); r["secs"] = round(time.time()-t0, 1)
        out.append(r)
        print(f"p={p:4d} chars={r['nch']:3d} trG={r['tr']:9.1f} lmax={r['lmax']:8.1f} "
              f"lmax/tr={r['lmax']/r['tr']:.3f} effrank={r['effrank']:5.1f} "
              f"maxdiag/meandiag={r['dmax']/r['dmean']:5.1f} offmax={r['offmax']:6.2f} "
              f"||P||={r['normP']:7.3f} trP={r['trP']:8.2f} logN^2={r['logN']**2:6.1f} ({r['secs']}s)")
    json.dump(out, open('gram_scale.json','w'), indent=1)
