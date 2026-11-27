"""atk/c/pn_diag.py -- quantify the implementation error of P_N(w) (and thus of the K block).

Compares three evaluations of log P_N(w):
  (i)   nc.logPN_batch (routeb default: exact Euler product p<=3e5 + analytic PNT tail E_1)
  (ii)  nc.logPN_analytic (moebius prime-zeta series, P0=3000)
  (iii) semi-exact reference: sum_{p<=3e5} log(1+x_p) + sum_{3e5<p<=1e7} p^{-1-w} - (1/2) sum_{3e5<p<=1e7} p^{-2-2w}
The residual tail beyond 1e7 is ~1e-9, so (iii) is a reliable reference.
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import num_core as nc

X1 = 3.0e5
X2 = 1.0e7
pr = lc.primes_upto(int(X2)).astype(float)
pr = pr[pr > 2]
print('primes <=1e7:', len(pr), flush=True)
p1 = pr[pr <= X1]
p2 = pr[pr > X1]
print('  <=3e5:', len(p1), ' >3e5:', len(p2), flush=True)

alpha = 0.06; N = 194; dt = alpha/2
rhos = [2*alpha, alpha+0.125]
lags = [0, 3, 10, 20, 40]
ws = [rho + 1j*l*dt for rho in rhos for l in lags]

def ref(w):
    x = p1**(-w)
    ex = np.log1p(x/(p1-2.0)).sum()
    t1 = np.sum(p2**(-1.0-w))
    t2 = np.sum(p2**(-2.0-2.0*w))
    return ex + t1 - 0.5*t2

rows = []
for w in ws:
    r = ref(w)
    lb = complex(nc.logPN_batch(np.array([w]), N)[0])
    la = complex(nc.logPN_analytic(np.array([w]), N)[0])
    rows.append(dict(w=[float(w.real), float(w.imag)], ref=float(r.real),
                     logPN_batch=float(lb.real), logPN_analytic=float(la.real),
                     err_batch=float((lb-r).real), err_analytic=float((la-r).real)))
    print(f'w={w.real:.3f}+{w.imag:.4f}i  ref={r.real:+.6f}  '
          f'batch-ref={(lb-r).real:+.2e}  analytic-ref={(la-r).real:+.2e}', flush=True)
json.dump(rows, open(os.path.join(ROOT,'atk','c','pn_diag.json'),'w'), indent=1)
print('saved pn_diag.json')
