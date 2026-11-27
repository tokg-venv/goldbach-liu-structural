
import sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import num_core as nc
import mpmath as mp
mp.mp.dps = 30
print("zeta_derivs accuracy vs Nn for large |s|")
for y in [10., 30., 60., 100., 250., 500.]:
    s = complex(1.08, y)
    zm = mp.zeta(mp.mpc(s)); z1=mp.zeta(mp.mpc(s),derivative=1); z2=mp.zeta(mp.mpc(s),derivative=2)
    pm = z2/zm-(z1/zm)**2
    row=[]
    for Nn in [65, 85, 105, 125, 145, 165, 205]:
        z,zp,zpp = nc.zeta_derivs(np.array([s]), Nn=Nn, K=20)
        row.append(abs((zpp[0]/z[0]-(zp[0]/z[0])**2)-pm)/abs(pm))
    print(f"  y={y:6.1f}: " + "  ".join(f"Nn={Nn}:{e:.1e}" for Nn,e in zip([65,85,105,125,145,165,205],row)))
print()
print("D_batch error breakdown at w=0.08+30i: per-m Psi2 accuracy")
w=complex(0.08,30)
for m in [1,2,3,4]:
    sv = m*(1+w)
    z,zp,zpp = nc.zeta_derivs(np.array([sv]), Nn=64, K=20)
    ours = zpp[0]/z[0]-(zp[0]/z[0])**2
    zm = mp.zeta(mp.mpc(sv)); z1=mp.zeta(mp.mpc(sv),derivative=1); z2=mp.zeta(mp.mpc(sv),derivative=2)
    pm = z2/zm-(z1/zm)**2
    z2b,zp2,zpp2 = nc.zeta_derivs(np.array([sv]), Nn=14, K=12)
    ours14 = zpp2[0]/z2b[0]-(zp2[0]/z2b[0])**2
    print(f"  m={m} sv={sv}: Nn64 rel={abs(ours-pm)/abs(pm):.2e} Nn14 rel={abs(ours14-pm)/abs(pm):.2e}")
