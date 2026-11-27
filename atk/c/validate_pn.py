"""atk/c/validate_pn.py -- validate the two new log P_N evaluators against cutoff-variation."""
import sys, os, math
import numpy as np
from scipy.special import exp1
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'audit','a'), os.path.join(ROOT,'atk','c')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
from build_n2 import logPN_A, logPN_B, _prime_factors

_PRcache = {}
def prX(X):
    X = float(X)
    if X not in _PRcache:
        p = lc.primes_upto(int(X)).astype(float); _PRcache[X] = p[p > 2]
    return _PRcache[X]

def logPN_X(w, N, X):
    """same formula as logPN_A but arbitrary cutoff X (for convergence validation)"""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    pr = prX(X); keep = (int(N) % pr.astype(np.int64)) != 0; p = pr[keep]
    out = np.zeros(len(w), dtype=np.complex128)
    step = 256
    for i0 in range(0, len(w), step):
        wc = w[i0:i0+step]
        out[i0:i0+step] = np.log1p((p[None,:]**(-wc[:,None]))/(p[None,:]-2.0)).sum(axis=1)
    L = math.log(X)
    for m in range(1, 6):
        sgn = (-1.0)**(m+1)/m
        for k in range(0, 10):
            coef = sgn*math.comb(k+m-1, m-1)*(2.0**k)
            d = k + m - 1 + m*w
            out += coef*exp1(d*L)
    return out

N = 194; alpha = 0.06; dt = alpha/2
ws = np.array([rho + 1j*l*dt for rho in (0.12, 0.125+0.06) for l in (0, 3, 10, 20, 100, 400, 667)])
for w in ws:
    a = complex(logPN_A(np.array([w]), N)[0])
    b = complex(logPN_B(np.array([w]), N)[0])
    r1 = complex(logPN_X(np.array([w]), N, 1e5)[0])
    r2 = complex(logPN_X(np.array([w]), N, 1e6)[0])
    print(f'w={w.real:.3f}+{w.imag:7.2f}i  A-B={abs(a-b):.2e}  A(X1e5)-A={abs(r1-a):.2e}  A(X1e6)-A={abs(r2-a):.2e}  B-A(X1e6)={abs(b-r2):.2e}')
