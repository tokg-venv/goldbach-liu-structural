
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import num_core as nc, ll_core as lc
import mpmath as mp
mp.mp.dps = 30

print("== zeta_derivs adaptive accuracy ==")
for y in [30., 100., 250., 500., 1000.]:
    s = complex(1.08, y)
    z,zp,zpp = nc.zeta_derivs(np.array([s]))
    zm = mp.zeta(mp.mpc(s)); z1=mp.zeta(mp.mpc(s),derivative=1); z2=mp.zeta(mp.mpc(s),derivative=2)
    pm = z2/zm-(z1/zm)**2
    print(f"  y={y}: rel={abs((zpp[0]/z[0]-(zp[0]/z[0])**2)-pm)/abs(pm):.2e}")

print("\n== logPN: exact-E1 tail vs ll_core numeric tail ==")
for w in [complex(0.08,0.0), complex(0.16,0.5), complex(0.225,3.0), complex(0.16,30.0), complex(0.25,100.0)]:
    a = nc.logPN_batch(np.array([w]),194)[0]; b = lc.log_P_N(w,194)
    print(f"  w={w}: E1={a:.10f} ll_core={b:.10f} diff={abs(a-b):.2e}")

print("\n== logPN: X=3e5 vs X=1e6 (exact E1 tail), large |Im| ==")
PR6 = lc.primes_upto(1_000_000); PR6 = PR6[PR6>2].astype(float)
for w in [complex(0.08,0.0), complex(0.08,1.0), complex(0.08,10.0), complex(0.08,30.0), complex(0.16,30.0), complex(0.225,100.0), complex(0.25,300.0)]:
    a = nc.logPN_batch(np.array([w]),194)[0]
    b = nc.logPN_batch(np.array([w]),194,X=1e6,primes=PR6,LPR=np.log(PR6))[0]
    print(f"  w={w}: X3e5={a:.10f} X1e6={b:.10f} diff={abs(a-b):.2e}")

print("\n== D_batch vs ll_core at various w (adaptive Nn) ==")
for w in [complex(0.08,0.0), complex(0.08,30.0), complex(0.08,100.0), complex(0.16,60.0), complex(0.25,300.0)]:
    a = nc.D_batch(np.array([w]),194)[0]; b = lc.D_N(w,194)
    print(f"  w={w}: ours={a:.10f} mpmath={b:.10f} diff={abs(a-b):.2e}")
