"""atk/d/validate_kernel.py -- validate the analytic point-value formulas
   P_N(s,sbar) = (2/phi) sum_chi |g_chi(s)|^2,  D_N(2 sigma), K_N(s,sbar)
against the discrete blocks MP,MD,MK stored by rig/s3/build.py (paper caliber).
"""
import sys, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,"audit","a"))
import ll_core as lc
from g_imprim import g_imprim_grid

z = np.load(os.path.join(ROOT,"rig","s3","op.npz"), allow_pickle=True)
MP, MD, MK, A = z["MP"], z["MD"], z["MK"], z["A"]
ts = z["ts"]; dt = float(z["dt"]); alpha = float(z["alpha"]); beta = float(z["sig"][1])
M = len(ts)
CHI,_ = lc.char_table(97); SN = lc.S_ser(194)
print("shapes", MP.shape, A.shape, "dt", dt, "alpha", alpha, "beta", beta, "M", M)

for jj in [0, 100, 333, 500]:
    t = float(ts[jj])
    for which in [0,1]:
        sig = alpha if which==0 else beta
        s = complex(sig, t)
        idx = which*M + jj
        P = (2.0/96.0)*float(np.sum(np.abs(g_imprim_grid(np.array([s]), p=97, CHI=CHI))**2))
        D = lc.D_N(2*sig, 194).real
        K = lc.K_N_fact(s, s.conjugate(), SN, 194)
        w2 = abs(1+s)**2
        diagP = dt*P/w2; diagD = dt*D/w2; diagK = dt*K.real/w2
        print(f"sigma={sig:.2f} t={t:+.3f} idx={idx}:"
              f" P_ana={P:+.6e} vs MPdiag={MP[idx,idx].real:+.6e}"
              f" | D_ana={D:+.6e} vs MDdiag={MD[idx,idx].real:+.6e}"
              f" | K_ana={K.real:+.6e} vs MKdiag={MK[idx,idx].real:+.6e}")
