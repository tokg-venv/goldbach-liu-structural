
import sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np, math
import num_core as nc
import mpmath as mp
mp.mp.dps = 30

for s in [complex(1.08,0), complex(1.08,2), complex(1.25,0), complex(2.16,0), complex(1.08,0.3)]:
    z,zp,zpp = nc.zeta_derivs(np.array([s]))
    zm = mp.zeta(mp.mpc(s)); z1=mp.zeta(mp.mpc(s),derivative=1); z2=mp.zeta(mp.mpc(s),derivative=2)
    print(f"s={s}")
    print(f"  zeta   ours={z[0]:.14g}  mp={zm}")
    print(f"  zeta'  ours={zp[0]:.14g} mp={z1}   rel={abs(zp[0]-complex(z1))/abs(z1):.2e}")
    print(f"  zeta'' ours={zpp[0]:.14g} mp={z2} rel={abs(zpp[0]-complex(z2))/abs(z2):.2e}")
    psi_ours = zpp[0]/z[0]-(zp[0]/z[0])**2
    psi_mp = z2/zm-(z1/zm)**2
    print(f"  Psi2 ours={psi_ours:.12g} mp={psi_mp}")
print()
print("digamma/trigamma check:")
for z in [complex(1.08,0), complex(1.08,2), complex(5.0,0), complex(20.0,0), complex(1.25,0)]:
    print(z, nc.digamma_c(np.array([z]))[0], complex(mp.digamma(mp.mpc(z))), nc.trigamma_c(np.array([z]))[0], complex(mp.polygamma(1,mp.mpc(z))))
