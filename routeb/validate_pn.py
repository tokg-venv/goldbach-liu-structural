
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as lc, num_core as nc
import mpmath as mp
mp.mp.dps = 30

print("== prime_zeta vs direct prime sum (including p=2) ==")
PR = lc.primes_upto(2_000_000).astype(float)   # includes 2
for s in [complex(2.16,0), complex(2.16,7.3), complex(3.0,20.0), complex(2.5,100.0), complex(1.08,0)]:
    a = nc.prime_zeta(np.array([s]))[0]
    b = np.sum(PR**(-s))
    # Re=1.08: direct sum converges slowly; compare only Re>=2
    print(f"  s={s}: mobius={a:.12f} direct={b:.12f} reldiff={abs(a-b)/abs(b):.2e}")

print("\n== logPN_analytic P0 dependence ==")
for w in [complex(0.08,0), complex(0.08,2.0), complex(0.16,0), complex(0.225,0), complex(0.25,1.0)]:
    vals = [nc.logPN_analytic(np.array([w]),194,P0=P0)[0] for P0 in [1000, 3000, 8000]]
    print(f"  w={w}: " + "  ".join(f"P0={p}:{v.real:.10f}" for p,v in zip([1000,3000,8000],vals)))

print("\n== brute-force Euler product over primes to 1e7 (with E1 tail) ==")
PRbig = lc.primes_upto(10_000_000); PRbig = PRbig[PRbig>2].astype(float)
for w in [complex(0.08,0), complex(0.08,2.0), complex(0.16,0), complex(0.16,2.0), complex(0.225,0)]:
    direct = np.sum(np.log1p(PRbig**(-w)/(PRbig-2.0)))
    X = 1e7
    tail = nc.tail_int_batch(np.array([w]), X)[0] - 0.5*nc.tail_int_batch(np.array([2*w]), X)[0]
    print(f"  w={w}: direct+tail={direct+tail:.8f} analytic={nc.logPN_analytic(np.array([w]),194)[0]:.8f}")

print("\n== timings ==")
ws = 0.16 + 1j*np.linspace(-5,5,20001)
t0=time.time(); r=nc.logPN_analytic(ws,194); print(f"  logPN_analytic 20001 pts: {time.time()-t0:.2f}s -> per 150k {(time.time()-t0)/20001*150000:.0f}s")
t0=time.time(); dd=nc.D_batch(ws,194); print(f"  D_batch 20001 pts: {time.time()-t0:.2f}s -> per 150k {(time.time()-t0)/20001*150000:.0f}s")
