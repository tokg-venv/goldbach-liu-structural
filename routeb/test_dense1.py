
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as lc
import toperator as to
import num_core as nc

t0=time.time()
op = to.Op(N=194, alpha=0.10, beta=0.125, T=5.0, dt=0.05, verbose=True)
print("build secs", round(time.time()-t0,1), "M=",op.M, "n=",op.Mtot)
t0=time.time()
A = op.A_matrix(); print("A secs", round(time.time()-t0,1))
t0=time.time()
Dm = op.dense(A); print("dense secs", round(time.time()-t0,1))
print("herm check ||M-M^H||/||M|| =", np.linalg.norm(Dm-Dm.conj().T)/np.linalg.norm(Dm))
ev = np.linalg.eigvalsh(Dm)
print("eig min/max:", ev[0], ev[-1], " ||T||=", max(abs(ev[0]),abs(ev[-1])))
print("top 5 |eig|:", np.sort(np.abs(ev))[::-1][:5])
print("trace:", ev.sum(), " ||M||_F:", np.linalg.norm(Dm))
v = np.random.default_rng(1).standard_normal(op.Mtot)+1j*np.random.default_rng(2).standard_normal(op.Mtot)
op.A = A
t0=time.time(); mv = op.matvec(v); print("matvec secs", round(time.time()-t0,3))
ref = Dm @ v
print("matvec vs dense rel err:", np.linalg.norm(mv-ref)/np.linalg.norm(ref))
