
import sys, time, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
t0=time.time()
C2 = c2_interval(1000000)
print('C2 =', C2, 'width', float(C2.b-C2.a), '%.1fs'%(time.time()-t0))
d14, S14 = delta_N_interval(14002, C2)
d30, S30 = delta_N_interval(30030, C2)
print('delta_N(14002) =', d14, 'width', float(d14.b-d14.a))
print('delta_N(30030) =', d30, 'width', float(d30.b-d30.a))
print('check 30030 vs 0.4323102395875476: lo-err=', float(d30.a)-0.4323102395875476, 'hi-err=', float(d30.b)-0.4323102395875476)
print('S(14002)=',S14,'S(30030)=',S30)
np.savez('rig2/data/c2.npz', C2_a=float(C2.a), C2_b=float(C2.b))
