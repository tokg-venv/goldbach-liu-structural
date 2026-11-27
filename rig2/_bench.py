
import numpy as np, mpmath as mp, sys, time
print('numpy', np.__version__, 'mpmath', mp.__version__, 'python', sys.version.split()[0])
print('longdouble eps', np.finfo(np.longdouble).eps, 'nmant', np.finfo(np.longdouble).nmant, 'nbytes', np.dtype(np.longdouble).itemsize)
mp.mp.dps=40
x=mp.iv.mpf(2); y=mp.iv.mpf(3)
t0=time.time()
s=mp.iv.mpf(0)
for i in range(2000):
    s= s + mp.iv.log(x)/mp.iv.sqrt(y)
print('2000 iv ops:', time.time()-t0, s)
t0=time.time()
s=mp.mpf(0)
for i in range(2000):
    s= s + mp.log(mp.mpf(2))/mp.sqrt(mp.mpf(3))
print('2000 mpf ops:', time.time()-t0)
