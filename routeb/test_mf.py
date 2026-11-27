
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import toperator as to

t0=time.time()
op = to.Op(N=194, alpha=0.10, beta=0.125, T=5.0, dt=0.05)
op.A = op.A_matrix()
print("setup", round(time.time()-t0,1),"s; M=",op.M,"n=",op.Mtot)
v = np.random.default_rng(7).standard_normal(op.Mtot)+1j*np.random.default_rng(8).standard_normal(op.Mtot)
Dm = op.dense(op.A)
print("dense vs matvec:", np.linalg.norm(Dm@v - op.matvec(v))/np.linalg.norm(Dm@v))
t0=time.time(); evd = np.linalg.eigvalsh(Dm); print("dense eig", round(time.time()-t0,2),"s ||T||=", max(abs(evd[0]),abs(evd[-1])))
t0=time.time()
nrm, ev, nb = to.lanczos_extreme(op, niter=150, verbose=True)
print("lanczos", round(time.time()-t0,2),"s -> ||T||=", nrm, " iters=",nb)
print("top Ritz:", np.sort(np.abs(ev))[::-1][:6])
