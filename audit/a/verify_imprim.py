# audit/a/verify_imprim.py -- cross-validation of the paper-convention g_chi
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g_imprim as gi
import ll_core as lc
from scipy.special import digamma

p = 97; CHI, js = lc.char_table(p)
print("nch =", CHI.shape[0], " odd chars mod 97;  phi(194)/2 = 48")

# ---------- 0. hurwitz arrays vs ll_core.hurwitz / hurwitz_d ----------
a = np.array([1/p, 5/p, 0.7, 96/194])
us = np.array([0.6+3.1j, 1.1+0j, 0.54-12j, 0.58+19.3j])
Z, Zd = gi.hurwitz_d_arrays(us, a)
errZ = 0.0; errD = 0.0
for i in range(len(a)):
    ref = lc.hurwitz(us, np.full(len(us), a[i]))
    h = 1e-6
    refd = (lc.hurwitz(us + h, np.full(len(us), a[i])) - lc.hurwitz(us - h, np.full(len(us), a[i])))/(2*h)
    errZ = max(errZ, float(np.max(np.abs(Z[i]-ref))))
    errD = max(errD, float(np.max(np.abs(Zd[i]-refd))))
print(f"[chk0] hurwitz value  maxerr = {errZ:.3e}")
print(f"[chk0] hurwitz d/du   maxerr = {errD:.3e}   (finite-difference ref, h=1e-6)")

# ---------- 1. vectorised g_prim vs ll_core.g_chi ----------
sg = np.array([complex(0.04, -19.9), complex(0.06, -3.3), complex(0.10, 0.0),
               complex(0.125, 7.7), complex(0.08, 19.95)])
Gp = gi.g_prim_grid(sg, p, CHI)
err = 0.0
for i, s in enumerate(sg):
    ref = lc.g_chi(s, p, CHI)
    err = max(err, float(np.max(np.abs(Gp[:, i]-ref)/np.abs(ref))))
print(f"[chk1] g_prim vectorised vs ll_core.g_chi   max rel err = {err:.3e}")

# ---------- 2. Euler factor identity L_2p(u) = L_p(u)(1-chi(2)2^-u) ----------
res_p = np.arange(1, p)/float(p)
res_2p, vals_2p = gi.residues_and_chi(p, 2*p, CHI)
u0 = np.array([0.54+0.7j, 0.6-5.1j, 1.3+2.2j, 2.0+0.0j])
Z1, _ = gi.hurwitz_d_arrays(u0, res_p); Lp_ = p**(-u0)[None, :]*(CHI @ Z1)
Z2, _ = gi.hurwitz_d_arrays(u0, res_2p); L2_ = (2*p)**(-u0)[None, :]*(vals_2p @ Z2)
chi2 = CHI[:, (2 % p)-1]
fac = 1.0 - chi2[:, None]*(2.0**(-u0))[None, :]
print(f"[chk2] ||L_194 - L_97*(1-chi2*2^-u)||/||L_194|| = "
      f"{float(np.max(np.abs(L2_-Lp_*fac)/np.abs(L2_))):.3e}")

# ---------- 3. two independent paths for g_imprim ----------
Gi = gi.g_imprim_grid(sg, p, CHI)
Gd = gi.g_imprim_direct(sg, p, CHI)
print(f"[chk3] g_imprim Euler-factor path vs direct mod-194 Hurwitz: "
      f"max abs diff = {float(np.max(np.abs(Gi-Gd))):.3e}  (rel "
      f"{float(np.max(np.abs(Gi-Gd)/np.abs(Gd))):.3e})")

sg2 = np.array([complex(aa, t) for aa in (0.04, 0.06, 0.08, 0.10, 0.125)
                for t in (-20.0, -7.3, 0.0, 5.1, 19.99)])
Gi2 = gi.g_imprim_grid(sg2, p, CHI); Gd2 = gi.g_imprim_direct(sg2, p, CHI)
print(f"[chk3b] over 25 grid points: max abs diff = {float(np.max(np.abs(Gi2-Gd2))):.3e}")

# ---------- 4. eq (3.8) consistency check ----------
u2 = np.array([2.0+0j])
Lp2 = gi.logderiv_grid(u2, res_p, CHI, p)          # primitive L'/L(2)
chi2b = CHI[:, (2 % p)-1]
e2 = (math.log(2.0)*chi2b)/(2.0**2.0 - chi2b)      # e_chi(2)
L2 = Lp2[:, 0][:, None] + e2[:, None]               # L'/L(2, chi_194)
e1 = gi.e_chi_grid(sg, CHI)
def Lt_ratio(uu):
    return 0.5*math.log(p/math.pi) + 0.5*digamma((uu+1.0)/2.0) + gi.logderiv_grid(np.atleast_1d(uu), res_p, CHI, p)
Zchi = Lt_ratio(0.5+sg) - Lt_ratio(2.0)
psi34 = digamma(0.75 + np.asarray(sg)/2.0)[None, :]
psi32 = float(digamma(1.5))
rhsB = Zchi + L2 - 0.5*psi34 + 0.5*psi32 + e1 - e2[:, None]
rhsA = Zchi + L2 - 0.5*psi34 - psi32 + e1 - e2[:, None]
lhs = gi.logderiv_grid(0.5+sg, res_2p, vals_2p, 2*p)   # direct mod-194
print(f"[chk4] eq(3.8) reading B (+1/2 G'/G(3/2)): max |RHS-LHS| = {float(np.max(np.abs(rhsB-lhs))):.3e}")
print(f"[chk4] eq(3.8) literal OCR    (-G'/G(3/2)): max |RHS-LHS| = {float(np.max(np.abs(rhsA-lhs))):.3e}")
print(f"        psi(3/2) = {psi32:.8f};  typical |g| = {float(np.mean(np.abs(lhs))):.3f}")
print("VERIFY DONE")
