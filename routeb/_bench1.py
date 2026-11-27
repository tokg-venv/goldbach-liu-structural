
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import numpy as np, math
import ll_core as lc
import mpmath as mp
mp.mp.dps = 25

t0=time.time(); n=500
for i in range(n):
    lc._Psi_mp(mp.mpc(1.08+0.02*i))
t1=time.time()
print(f"_Psi_mp: {(t1-t0)/n*1e6:.1f} us/call -> 150k cost {(t1-t0)/n*150000:.1f}s")

for y in [0.0, 0.2, 2.0, 9.0, 30.0, 100.0]:
    s = 1.08+1j*y
    a = lc._Psi_series(np.array([s]))[0]
    b = lc._Psi_mp(mp.mpc(s))
    print(f"s={s}: series={a:.10f} mp={b:.10f} absdiff={abs(a-b):.3e} rel={abs(a-b)/abs(b):.2e}")

PRv = lc._PR_XP_o.astype(float)
print("num primes:", len(PRv), "X=", lc._XP)
def logPN_batch(w_arr, N):
    w = np.asarray(w_arr, dtype=np.complex128)
    tot = np.zeros(len(w), dtype=np.complex128)
    for i0 in range(0, len(PRv), 2000):
        p = PRv[i0:i0+2000]
        x = p[None,:]**(-w[:,None])/(p[None,:]-2)
        tot += np.log1p(x).sum(axis=1)
    return tot
wsmall = 0.08 + 1j*np.linspace(0, 10, 200)
t0=time.time(); r = logPN_batch(wsmall, 194); t1=time.time()
print(f"P_N batch 200 pts x{len(PRv)}p: {t1-t0:.2f}s -> per 150k pts {(t1-t0)/200*150000:.0f}s")
for j in [0, 50, 199]:
    ref = lc.log_P_N(wsmall[j], 194)
    print(f"  w={wsmall[j]}: ours={r[j]:.10f} ll_core={ref:.10f} diff={abs(r[j]-ref):.2e}")
