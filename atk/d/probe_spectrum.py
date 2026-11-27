"""atk/d/probe_spectrum.py -- discrete operator blocks: lambda_max, trace, HS norm (rig/s3 op.npz).
Purpose: quantify the loss of each step in the paper's upper-bound chain
  ||T|| <= ||T||_HS <= ||P||_HS + ||D||_HS + ||K||_HS  (Thm 6.2), and the positivity/trace steps.
All numbers are for N=194, alpha=0.06, beta=1/8, T=10, dt=0.03 (rig/s3 build).
"""
import sys, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
z = np.load(os.path.join(ROOT,"rig","s3","op.npz"))
dt = float(z["dt"]); M = int(len(z["ts"]))
names = ["MP","MD","MK","MT"]
print(f"N=194 alpha=0.06 logN={math.log(194):.3f}  (logN)^2={math.log(194)**2:.2f}  dt={dt}  M={M}")
for nm in names:
    A = z[nm]
    ev = np.linalg.eigvalsh((A+A.conj().T)/2).real
    lam = float(np.max(np.abs(ev)))
    tr = float(np.trace(A).real)
    hs = float(np.sqrt(np.sum(np.abs(A)**2)))
    print(f"{nm}: lambda_max={lam:10.4f}  lambda_min={ev.min():10.4f}  tr={tr:10.4f}  ||A||_F={hs:10.4f}")
    # positivity check
    print(f"      smallest 6 eigenvalues: {np.round(np.sort(ev)[:6],4)}   largest 6: {np.round(np.sort(ev)[-6:],4)}")
