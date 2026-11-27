import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import phi, phi_d, Vfun, c_phi, G_arith, sigma_ser, Q_N, v_eval
print("c_phi: bump=%.12f sin4=%.12f plateau=%.12f"%(c_phi("bump"),c_phi("sin4"),c_phi("plateau")))
print("target: bump=%.12f sin4=%.12f plateau=%.12f"%tuple(c_phi(k)*sigma_ser(194)-G_arith(194,k) for k in ("bump","sin4","plateau")))
print("max|phi'| bump:", np.max(np.abs(phi_d(np.linspace(1/3,2/3,20001),"bump"))))
print("max|V| bump:", np.max(np.abs(Vfun(np.linspace(1/3,2/3,20001),"bump"))))
print("Q_N(alpha=.06): bump=%.6f sin4=%.6f"%(Q_N(194,0.06,0.125,"bump"),Q_N(194,0.06,0.125,"sin4")))
for T in (2,4,6,8,10,14,20,30):
    vv=v_eval(np.array([0.06+1j*T]),194,0.06,0.125,"bump",n=300)[0]
    print(f"  T={T:4.1f} |v_bump|={abs(vv):.3e}")
