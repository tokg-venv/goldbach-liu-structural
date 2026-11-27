import sys, os, math
import numpy as np
from scipy.special import exp1
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
pr = lc.primes_upto(3_000_000).astype(float); pr = pr[pr>2]
print('nprimes', len(pr))
w = 0.12
X1 = 3e5
sel = pr[(pr>X1)]
S = np.sum(sel**(-1.0-w))
print('exact sum 3e5<p<=3e6 p^-1.12 =', S)
print('E1(w log3e5)-E1(w log3e6) =', exp1(w*math.log(X1))-exp1(w*math.log(3e6)))
print('E1(w log3e5) =', exp1(w*math.log(X1)))
# also compare at other X
for X in (1e5, 3e5, 1e6):
    ex = np.sum(pr[pr>X]**(-1.0-w))
    ap = exp1(w*math.log(X))-exp1(w*math.log(3e6))
    print(f'X={X:.0e}: exact={ex:.6f}  approx={ap:.6f}  diff={ex-ap:+.3e}')
# exact logPN pieces
p1 = pr[pr<=X1]; x = p1**(-w)
A = np.log1p(x/(p1-2.0)).sum()
print('A = sum_{p<=3e5} log1p =', A)
# analytic (mobius) version: sum_{p<=3000} log1p + sum_{p>3000} (p^-1.12 - .5 p^-2.24 + ...)
p0=3000.0
p_lo = pr[pr<=p0]; p_hi = pr[pr>p0]
A0 = np.log1p(p_lo**(-w)/(p_lo-2.0)).sum()
S1 = np.sum(p_hi**(-1.0-w))
S2 = np.sum(p_hi**(-2.0-2.0*w))
S3 = np.sum(p_hi**(-3.0-3.0*w))
print('A0=',A0,' S1..3=',S1,S2,S3)
approx_analytic = A0 + S1 - 0.5*S2 + S3/3.0
print('logPN(analytic-ish) =', approx_analytic, ' (tail beyond 3e6 negligible? next: p^-2.24 tail)', )
