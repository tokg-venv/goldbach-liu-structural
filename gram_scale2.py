
import numpy as np, math, json, sys, time
from hurwitz import hurwitz, hurwitz_d
from gram_probe import char_matrix

def probe(p, sigmas=(0.06,0.125), T=25.0, dt=0.05):
    CHI, js = char_matrix(p); nch=len(js)
    av=np.arange(1,p)/p
    ts=np.arange(-T,T+1e-9,dt)
    U=np.zeros((nch,len(sigmas)*len(ts)),dtype=np.complex128); c=0
    for sig in sigmas:
        for t in ts:
            s=complex(0.5+sig,t)
            Z=hurwitz(s,av); Zd=hurwitz_d(s,av)
            L=(p**(-s))*(CHI@Z); Lp=(p**(-s))*(CHI@Zd)-math.log(p)*L
            U[:,c]=(Lp/L)/(1+0.5+sig+1j*t); c+=1
    G=(U*dt)@U.conj().T
    ev=np.linalg.eigvalsh(G)[::-1].real
    d=np.diag(G).real
    off=np.abs(G-np.diag(d))
    return dict(p=p, nch=nch, tr=float(ev.sum()), lmax=float(ev[0]), logN=math.log(2*p),
                norm=float(2.0/(p-1)*ev[0]), trP=float(2.0/(p-1)*ev.sum()),
                offmean=float(off.sum()/(nch*(nch-1))), dmean=float(d.mean()),
                effrank=float(ev.sum()**2/(ev**2).sum()))

if __name__=="__main__":
    out=[]
    for p in [int(x) for x in sys.argv[1:]]:
        t0=time.time(); r=probe(p); r["secs"]=round(time.time()-t0,1); out.append(r)
        print(f"p={p:4d} nch={r['nch']:4d} trG={r['tr']:10.1f} lmax={r['lmax']:9.1f} lmax/tr={r['lmax']/r['tr']:.4f} "
              f"||P||={r['norm']:7.3f} trP={r['trP']:8.2f} logN={r['logN']:.2f} logsq={r['logN']**2:6.1f} "
              f"off/diag={r['offmean']/r['dmean']:.3f} effrank={r['effrank']:.0f} ({r['secs']}s)", flush=True)
    json.dump(out, open('gram_scale2.json','w'), indent=1)
