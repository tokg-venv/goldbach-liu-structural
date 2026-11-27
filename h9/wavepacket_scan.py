
import sys, os, math, numpy as np
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"; sys.path.insert(0,ROOT)
def load(N,dt=0.1,T=10.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T))); return {k:z[k] for k in z.files}
N=2986; d=load(N); ts=d['ts']; nt=len(ts); alpha=float(d['alpha']); beta=float(d['beta']); den=d['den']
M=0.1*d['E']/den; Mh=0.5*(M+M.conj().T)
ev=np.linalg.eigvalsh(Mh); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
gam=np.array([alpha]*nt+[beta]*nt); tt=np.concatenate([ts,ts])
X0=math.log(N/2.)
print("||T||=%.5f  X0=%.3f"%(nrm,X0))
print(" W      sup_q     (t0,xi0)        note")
for W in [0.05,0.1,0.2,0.35,0.5,0.8,1.0,1.5,2.0,3.0,4.0,6.0,8.0,10.0]:
    best=(-1,None)
    for t0 in np.linspace(-9,9,25):
        g=np.exp(-0.5*((ts-t0)/W)**2)
        if g.max()<1e-3: continue
        for xi0 in np.linspace(-24,24,97):
            amp=np.exp((gam+1j*tt)*xi0)*np.concatenate([g,g])
            q=abs(float((amp.conj()@Mh@amp).real))/float(np.vdot(amp,amp).real)
            if q>best[0]: best=(q,(t0,xi0))
    print(" %-5g  %.5f   t0=%+5.1f xi0=%+6.2f   q/||T||=%.3f"%(
        W,best[0],best[1][0],best[1][1],best[0]/nrm))
