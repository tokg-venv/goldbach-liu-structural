
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'falsify'))
import numpy as np
from hexid import make_b, v_riesz, norm_formula
N=194; alpha=0.10; beta=0.125
b,bd = make_b(N,6.0,12.0)
f = lambda u: b(N*np.asarray(u,dtype=float)); fd = lambda u: N*bd(N*np.asarray(u,dtype=float))
vf, sf = v_riesz(f, fd, N, alpha, beta, "sqrt")
print("tau support:", sf)
for t in [0,5,10,20,50,100,200]:
    print(f"  |v_f(alpha+{t}i)| = {abs(vf(np.array([alpha+1j*t]))[0]):.6e}   |v_f(beta+{t}i)|={abs(vf(np.array([beta+1j*t]))[0]):.6e}")
print("formula norm:", norm_formula(f,fd,N,alpha,beta,"sqrt"))
for T,dt in [(20,0.05),(100,0.02),(500,0.01),(2000,0.01)]:
    t = -T + dt*np.arange(int(round(2*T/dt))+1)
    s = np.concatenate([alpha+1j*t, beta+1j*t])
    V = vf(s)
    print(f"  T={T} dt={dt}: dt*sum|v|^2 = {dt*np.sum(np.abs(V)**2):.6f}")
