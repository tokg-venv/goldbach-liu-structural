
import numpy as np, ll_core as L
print("C_COEFF:", L.C_COEFF)
print("Psi_mp(3) =", L._Psi_mp(3))
print("Psi_series([6]) =", L._Psi_series([np.complex128(6)]))
print("Psi_series([9]) =", L._Psi_series([np.complex128(9)]))
print("D_N(2) =", L.D_N(2.0))
w=np.array([2.0+0j])
for m in range(1,8):
    s = m*(1+w)
    print(m, s, L._Psi_series(s) if m>1 else L._Psi_mp(__import__('mpmath').mpc(s[0])) if False else "")
