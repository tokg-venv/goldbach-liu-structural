
import time, mpmath as mp
mp.mp.dps = 20
s = mp.mpf('0.6') + mp.mpf('3.1')*1j
t0=time.time()
for a in range(1,200):
    v = mp.zeta(s, mp.mpf(a)/97)
print("200 hurwitz:", round(time.time()-t0,3), "s")
t0=time.time()
try:
    v2 = mp.zeta(s, mp.mpf(1)/97, 1)
    print("derivative ok, val =", mp.nstr(v2, 12))
except Exception as e:
    print("derivative err:", type(e).__name__, e)
print("time with deriv:", round(time.time()-t0,3), "s")
