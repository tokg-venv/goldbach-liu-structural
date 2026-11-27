import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import mpmath as mp
from riesz import psi_v, Vfun, phi, phi_d, _support
import numpy as np
mp.mp.dps = 30
N=194; a=0.06; b=0.125
t1,t2 = _support(N)
print("support:", t1, t2)
for kind in ("bump","sin4"):
    print("=== ", kind)
    # samples of psi
    taus = np.linspace(t1, t2, 9)
    print("  psi:", np.array2string(psi_v(taus,N,a,b,kind), precision=6))
    # mpmath direct quadrature of v(s) = 1/sqrt(2pi) Int psi(tau) e^{s tau} dtau
    f = lambda tau: mp.mpf(1)/mp.sqrt(2*mp.pi)*mp.mpf(psi_v(np.array([float(tau)]),N,a,b,kind)[0])*mp.e**(mp.mpc(x:=a, 0)*tau)
    for T in (5.0, 10.0, 20.0, 30.0):
        s = mp.mpc(a, T)
        val = mp.quad(lambda tau: mp.mpf(1)/mp.sqrt(2*mp.pi)*mp.mpf(float(psi_v(np.array([float(tau)]),N,a,b,kind)[0]))*mp.e**(s*mp.mpf(float(tau))), [t1, t2])
        # compare with v_eval
        from riesz import v_eval
        ve = v_eval(np.array([complex(a, T)]), N, a, b, kind, n=300)[0]
        print(f"   T={T:5.1f} mpmath={abs(val):.6e}  v_eval={abs(ve):.6e}")
