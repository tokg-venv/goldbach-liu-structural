import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import psi_v, _support, Vfun, phi, phi_d
N=194; a=0.06; b=0.125; t1,t2=_support(N)
kind="bump"
M=40001; tau=np.linspace(t1,t2,M); h=tau[1]-tau[0]
p=psi_v(tau,N,a,b,kind)
d1=np.diff(p)/h; d2v=np.diff(p,2)/h**2; d3=np.diff(p,3)/h**3; d4=np.diff(p,4)/h**4
print("max|psi|=%.4f max|d1|=%.4f max|d2|=%.4f max|d3|=%.4f max|d4|=%.4f"%(np.max(np.abs(p)),np.max(np.abs(d1)),np.max(np.abs(d2v)),np.max(np.abs(d3)),np.max(np.abs(d4))))
i2=np.argmax(np.abs(d2v)); print("worst d2 at tau=%.5f (frac %.4f) value %.3e; neighbours psi: %s"%(tau[i2],(tau[i2]-t1)/(t2-t1),d2v[i2],p[i2-3:i2+4]))
# print psi profile
for frac in np.linspace(0,1,21):
    tt=t1+frac*(t2-t1); print("  frac=%.2f tau=%.4f psi=%.6f"%(frac,tt,psi_v(np.array([tt]),N,a,b,kind)[0]))
print()
print("V at u grid:")
uu=np.linspace(1/3,2/3,21)
print(np.array2string(Vfun(uu,kind),precision=5))
print("V' finite diff check vs analytic: ")
h2=1e-6
Vp_num=(Vfun(uu+h2,kind)-Vfun(uu-h2,kind))/(2*h2)
print("num:",np.array2string(Vp_num,precision=4))
