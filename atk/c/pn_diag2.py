"""atk/c/pn_diag2.py -- corrected diagnostic: absolute accuracy of log P_N(w), and D/K symbol differences."""
import sys, os, math, json
import numpy as np
from scipy.special import exp1
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import num_core as nc

X1 = 3.0e5
pr = lc.primes_upto(int(1.0e7)).astype(float)
pr = pr[pr > 2]
p1 = pr[pr <= X1]; p2 = pr[pr > X1]
print('primes p1,p2:', len(p1), len(p2), flush=True)

def ref(w):
    """semi-exact log P_N (N=194): exact p<=3e5 then exact p<=1e7 with analytic E1 tail beyond 1e7
       (E1 approximation for sum_{p>X} p^{-s} verified to <5e-7 at X=3e5..3e6)"""
    x = p1**(-w)
    out = np.log1p(x/(p1 - 2.0)).sum()
    # expansion sum_{p>X1} [x_p - x_p^2/2 + x_p^3/3],  x_p=p^-w/(p-2)=sum_k 2^k p^(-k-1-w)
    L = math.log(X1)
    tot = 0.0
    for m in (1, 2, 3, 4):
        sgn = (-1.0)**(m + 1) / m
        acc = 0.0
        for k in range(0, 9):
            binom = math.comb(k + m - 1, m - 1)
            acc += binom * (2.0**k) * exp1((k + m - 1 + m*w)*L)
        tot += sgn*acc
    return out + tot

alpha = 0.06; N = 194; dt = alpha/2
ws = [rho + 1j*l*dt for rho in (2*alpha, alpha+0.125) for l in (0, 3, 10, 20, 40)]
rows = []
for w in ws:
    r = ref(w)
    lb = complex(nc.logPN_batch(np.array([w]), N)[0])
    la = complex(nc.logPN_analytic(np.array([w]), N)[0])
    rows.append(dict(w=[float(w.real), float(w.imag)], ref=float(r.real),
                     err_batch=float((lb - r).real), err_analytic=float((la - r).real),
                     batch_minus_analytic=float((lb - la).real)))
    print(f'w={w.real:.3f}+{w.imag:6.3f}i ref={r.real:+.6f}  batch-ref={(lb-r).real:+.2e}  '
          f'analytic-ref={(la-r).real:+.2e}  batch-analytic={(lb-la).real:+.2e}', flush=True)
json.dump(rows, open(os.path.join(ROOT,'atk','c','pn_diag.json'),'w'), indent=1)

# ---- D and zeta(1-w) cross checks
lags = np.arange(-(667), 668)*dt
for rho in (2*alpha, alpha+0.125):
    w = rho + 1j*lags
    D0 = nc.D_batch(w, N)
    # refined
    Dr = np.zeros_like(w)
    for m in range(1, len(lc.C_COEFF)+1):
        c = lc.C_COEFF[m-1]
        if c == 0: continue
        sv = m*(1.0+w)
        z, zp, zpp = nc.zeta_derivs(sv, Nn=112 if m == 1 else 56, K=26 if m == 1 else 20, adaptive=False)
        Dr += c*(zpp/z - (zp/z)**2)
    Dr -= lc._rm_small_primes(w, N)
    rel = np.abs(D0-Dr)/np.maximum(np.abs(D0), 1e-300)
    print(f'D rho={rho:.3f}: max rel diff default vs refined = {rel.max():.2e} at lag {lags[rel.argmax()]:.2f}', flush=True)
    z1 = np.array([lc.zeta_c(1-ww) for ww in w[::50]])
    z2 = nc.zeta_derivs(1-w[::50], Nn=96, K=24)[0]
    print(f'zeta(1-w) rho={rho:.3f}: max rel diff = {np.max(np.abs(z1-z2)/np.abs(z1)):.2e}', flush=True)
