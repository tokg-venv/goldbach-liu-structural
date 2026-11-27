import sys, os, math
import numpy as np
from scipy.special import exp1
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
pr = lc.primes_upto(3_000_000).astype(float); pr = pr[pr>2]
sel = pr[pr>3e5]
print('len sel', len(sel))
alpha=0.06; dt=alpha/2
for w in [0.12+0j, 0.12+0.09j, 0.12+0.3j, 0.12+0.6j, 0.12+1.2j, 0.12+3j, 0.185+0.6j, 0.12+10j, 0.12+20j]:
    ex = np.sum(sel**(-1.0-w))
    ap = exp1(w*math.log(3e5)) - exp1(w*math.log(3e6))
    print(f'w={w.real:.3f}+{w.imag:6.2f}i exact={ex.real:+.6f}{ex.imag:+.3e}i approx={ap.real:+.6f}{ap.imag:+.3e}i diff={abs(ex-ap):.2e}')
