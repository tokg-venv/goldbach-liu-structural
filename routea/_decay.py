import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import v_eval, psi_v, _support, Vfun, phi, phi_d
N=194; a=0.06; b=0.125
print("tau support", _support(N))
for x in (a,b):
    print(f"line x={x}")
    for T in (2,4,6,8,10,14,20,30):
        vv = v_eval(np.array([x+1j*T, x-1j*T, x+1j*0.0]), N, a, b, 'sin4', n=300)
        print(f"   T={T:5.1f}  |v|={abs(vv[0]):.3e}")
print()
print("psi scale:", np.max(np.abs(psi_v(np.linspace(*_support(N),500),N,a,b,'sin4'))))
# d^3 psi / dtau^3 jump indicator: check V near edge
u = 1/3+np.array([1e-3,1e-2,0.05,0.1,1/6])
print("u-1/3:", u-1/3)
print("V:", Vfun(u,'sin4'))
print("V/(u-1/3)^3:", Vfun(u,'sin4')/(u-1/3)**3)
print("phi'':", phi_d(u,'sin4'))
