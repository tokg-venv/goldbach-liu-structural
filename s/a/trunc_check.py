
"""s/a/trunc_check.py -- (phi/2)(A_+ - A_-) vs sum_chi g_chi : identity + truncation analysis.
N=194.  A_pm(s) = sum_{q^k = pm1 mod N} log q q^{-k(1/2+s)}.
Shows: (i) identity exact at Re(1/2+s)>1 (absolutely convergent);
       (ii) at strip points Re s=alpha,beta the PARTIAL sums converge only like X^{1/2-sigma}
            so h_* is not a finite prime sum: analytic continuation (L-values) is needed.
Writes s/a/trunc_check.json
"""
import numpy as np, json, math, os, time, cmath
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sys
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'r', 'n'))
import ll_core as LC
import ncore as NC

N = 194; phi = 96.0; half = phi / 2.0
X = 10**8
t0 = time.time()
P = LC.primes_upto(X).astype(np.int64)
print('primes<=1e8:', len(P), '%.1fs' % (time.time()-t0), flush=True)
Pk = P[(P > 2) & (P != 97)]           # k=1: q coprime to 194
logp = np.log(Pk.astype(float))
res = (Pk % N).astype(np.int64)
Xlist = [10**4, 10**5, 10**6, 10**7, 10**8]
idxX = {x: int(np.searchsorted(Pk, x, 'right')) for x in Xlist}

# higher prime powers k>=2 (absolutely convergent tail included up to same X)
pow_terms = []   # (residue, value_factor = log q * q^{-k*(1/2+s)} ) ; store q, k, logq
for k in range(2, 27):
    qmax = int(X ** (1.0 / k))
    if qmax < 2: break
    Q = LC.primes_upto(qmax).astype(np.int64)
    Q = Q[(Q > 2) & (Q != 97)]
    for q in Q:
        r = pow(int(q), k, N)
        if r == 1: sgn = +1
        elif r == N-1: sgn = -1
        else: continue
        pow_terms.append((sgn, float(q), k, math.log(q)))

cases = [(0.06, t) for t in (-5.0, -1.7, 0.0, 1.7, 5.0)] + \
        [(0.125, t) for t in (-3.0, 0.0, 3.0)] + \
        [(0.7, t) for t in (-2.0, 0.0, 2.0)]
svals = np.array([complex(sg, t) for sg, t in cases])
E = NC.g_paper_grid(N, svals).sum(axis=1)     # exact sum_chi g_chi(s)

out = []
for ic, (sg, t) in enumerate(cases):
    s = complex(sg, t); u = 0.5 + s
    base = logp * np.exp(-u * logp)           # log p * p^{-(1/2+s)}
    Ap1 = np.cumsum(np.where(res == 1, base, 0.0))
    Am1 = np.cumsum(np.where(res == N-1, base, 0.0))
    Apow = np.zeros(len(base) + 1, dtype=complex)
    # accumulate higher powers into a single scalar (independent of X thresholds used: approx; we add full set)
    accp = 0.0; accm = 0.0
    for sgn, q, k, lq in pow_terms:
        v = lq * cmath.exp(-(k * u) * math.log(q))
        if sgn > 0: accp += v
        else: accm -= v
    row = dict(sigma=sg, t=t, s=[s.real, s.imag],
               exact=complex(E[ic]), abs_exact=abs(E[ic]))
    Xv = []
    for x in Xlist:
        i = idxX[x] - 1
        Ap = (Ap1[i] if i >= 0 else 0) + accp
        Am = (Am1[i] if i >= 0 else 0) + accm
        D = half * (Ap - Am)
        Xv.append(dict(X=x, D=complex(D), err=abs(D - E[ic]), reldiff=abs(D - E[ic]) / abs(E[ic]),
                       Ap=complex(Ap), Am=complex(Am), abs_Ap=abs(Ap), abs_Am=abs(Am)))
    row['X'] = Xv
    out.append(row)
    print(f"sigma={sg:6.3f} t={t:+6.2f} |E|={abs(E[ic]):.6g} "
          + ' '.join(f"X={d['X']:.0e}:|err|={d['err']:.3g}" for d in Xv), flush=True)
json.dump(dict(N=N, sigma_cases=cases, rows=out,
               note='h_*(s) = E(s)/(1+s); D_X = phi/2 (A_+^X - A_-^X)'),
          open(os.path.join(ROOT, 's', 'a', 'trunc_check.json'), 'w'), indent=1, default=lambda z: [z.real, z.imag])
print('saved')