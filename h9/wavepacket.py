
"""h9/wavepacket.py -- direct phase-space (wave packet) test.

For a psi-DO with symbol sigma(t,xi), the Rayleigh quotient of a normalized wave packet
phi_{t0,xi0,W}(s) = e^{xi0 s} g_W(t-t0) equals sigma(t0,xi0) (+ lower order).
So   sup over ALL wave packets of |<phi,T phi>|/||phi||^2  ~  ||T||   for a psi-DO.
We measure that sup for the true T_N and compare with ||T_N||.
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"; sys.path.insert(0,ROOT)
import numpy as np
def load(N,dt=0.1,T=10.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T))); return {k:z[k] for k in z.files}
def run(N,dt=0.1,T=10.0):
    d=load(N,dt,T); ts=d['ts']; nt=len(ts); alpha=float(d['alpha']); beta=float(d['beta']); den=d['den']
    X0=math.log(N/2.); logN=math.log(N)
    M=dt*d['E']/den; Mh=0.5*(M+M.conj().T)
    ev=np.linalg.eigvalsh(Mh); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
    gam=np.array([alpha]*nt+[beta]*nt)
    tt=np.concatenate([ts,ts])
    E=np.exp(gam*0+1j*0)  # placeholder
    best=(-1,None)
    band=(-1,None)
    for W in [0.5,1.0,2.0,4.0,8.0]:
        for t0 in np.linspace(-8,8,17):
            g=np.exp(-0.5*((ts-t0)/W)**2)
            for xi0 in np.linspace(-31,31,125):
                amp=np.exp((gam+1j*tt)*xi0)*np.concatenate([g,g])
                n2=float(np.vdot(amp,amp).real)
                q=abs(float((amp.conj()@Mh@amp).real))/n2
                if q>best[0]: best=(q,(W,t0,xi0))
                if abs(xi0)>=X0 and q>band[0]: band=(q,(W,t0,xi0))
    return dict(N=N,norm=nrm,delta=float(d['delta']),X0=X0,logN=logN,
                best=max(best[0],0),arg=best[1],band=max(band[0],0),bandarg=band[1])
if __name__=="__main__":
    out={}
    for N in [2986,14002,30030]:
        r=run(N); out[N]=r
        print("N=%-6d ||T||=%.5f  sup over wave packets |q| = %.5f  at (W,t0,xi0)=(%g,%.1f,%.1f)   ratio=%.3f"%(
            N,r['norm'],r['best'],*r['arg'],r['norm']/r['best']))
        print("         restricted to |xi0|>X0=%.2f: sup=%.5f at (%g,%.1f,%.1f)   ||T||/sup=%.2f"%(
            r['X0'],r['band'],*r['bandarg'],r['norm']/r['band']))
        print("         delta_N=%.5f : sup_packet/delta=%.3f   ||T||/delta=%.3f"%(r['delta'],r['best']/r['delta'],r['norm']/r['delta']))
    json.dump({str(k):v for k,v in out.items()},open(os.path.join(ROOT,"h9","data","wavepacket.json"),"w"),indent=1,default=float)
