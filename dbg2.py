
import numpy as np, ll_core as L, warnings
w = np.array([2.0+0j])
tot = 0
for m in range(1, len(L.C_COEFF)+1):
    c = L.C_COEFF[m-1]
    if c == 0: continue
    s = m*(1+w)
    if m == 1:
        v = L._Psi_mp(__import__('mpmath').mp.mpc(s[0]))
    else:
        with warnings.catch_warnings(record=True) as rec:
            warnings.simplefilter("always")
            v = L._Psi_series(s)[0]
            if rec: print("  m=",m," warnings:",[str(r.message)[:40] for r in rec])
    print(f"m={m:2d} c={c:4d} s={s[0]} Psi={v}")
    tot += c*v
print("D_N(2)=", tot)
