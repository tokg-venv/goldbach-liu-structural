
"""Strip-width scaling of ||P_N|| = (2/phi) lambda_max(G), the operator norm of the
correlation component of the Li-Liu residual (computed exactly as a low-rank Gram matrix)."""
import numpy as np, math, json, sys, time
from hurwitz import hurwitz, hurwitz_d
from gram_probe import char_matrix

def normP(p, alpha, beta=0.125, T=15.0, dt=0.0125):
    CHI, js = char_matrix(p); nch=len(js)
    av = np.arange(1,p)/p
    ts = np.arange(-T, T+1e-9, dt)
    U = np.zeros((nch, 2*len(ts)), dtype=np.complex128)
    c=0
    for sig in (alpha, beta):
        for t in ts:
            s = complex(sig, t)                 # paper's strip variable s
            Z  = hurwitz(0.5+s, av); Zd = hurwitz_d(0.5+s, av)
            L  = (p**(-(0.5+s)))*(CHI@Z)
            Lp = (p**(-(0.5+s)))*(CHI@Zd) - math.log(p)*L
            U[:,c] = (Lp/L)/(1+s)               # kernel denominator 1+s
            c += 1
    G = (U*dt) @ U.conj().T
    ev = np.linalg.eigvalsh(G)[::-1].real
    phi = p-1
    return dict(p=p, alpha=alpha, beta=beta, T=T, dt=dt, nch=nch,
                trP=float(2.0/phi*ev.sum()), normP=float(2.0/phi*ev[0]),
                effrank=float(ev.sum()**2/(ev**2).sum()),
                lmax_over_tr=float(ev[0]/ev.sum()))

if __name__ == "__main__":
    out=[]
    for p in [97, 199]:
        for alpha in [0.10, 0.08, 0.06, 0.045, 0.035]:
            t0=time.time(); r=normP(p, alpha); r["secs"]=round(time.time()-t0,1); out.append(r)
            print(f"p={p:3d} a={alpha:<6} ||P||={r['normP']:8.3f} trP={r['trP']:9.2f} "
                  f"lmax/tr={r['lmax_over_tr']:.4f} effrank={r['effrank']:5.1f} 1/a={1/alpha:6.1f} ({r['secs']}s)", flush=True)
    json.dump(out, open('alpha_scan.json','w'), indent=1)
