
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as lc, num_core as nc

print("== logPN_analytic simplified: P0 dependence ==")
for w in [complex(0.08,0), complex(0.08,2.0), complex(0.16,0), complex(0.225,0), complex(0.25,1.0), complex(0.1,0.5)]:
    vals = [nc.logPN_analytic(np.array([w]),194,P0=P0)[0] for P0 in [1000, 3000, 8000]]
    print(f"  w={w}: " + "  ".join(f"P0={p}:{v.real:.10f}" for p,v in zip([1000,3000,8000],vals)))

print("\n== timing (main bottleneck) ==")
for npts in [20001]:
    ws = 0.16 + 1j*np.linspace(-5,5,npts)
    t0=time.time(); r=nc.logPN_analytic(ws,194); dt1=time.time()-t0
    print(f"  logPN_analytic {npts} pts: {dt1:.2f}s -> per 150k {dt1/npts*150000:.0f}s")
    t0=time.time(); dd=nc.D_batch(ws,194); dt2=time.time()-t0
    print(f"  D_batch {npts} pts: {dt2:.2f}s -> per 150k {dt2/npts*150000:.0f}s")
    t0=time.time(); zz=nc.zeta_derivs(1-ws); dt3=time.time()-t0
    print(f"  zeta(1-w) {npts} pts: {dt3:.2f}s -> per 150k {dt3/npts*150000:.0f}s")
