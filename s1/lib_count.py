"""s1/lib_count.py -- exact counting of resonant pairs (m,n) with n = +-m mod N in the band.

Definitions (task-64 Step 1):
  C(Xi,N) = #{(m,n): 1<=m,n<=X, (mn,N)=1, n = +-m (N), m != n},  X = e^Xi = (N/2)e^s
  W1      = sum over same set of Lambda(m)Lambda(n)/sqrt(mn)      [= sum b_m b_n]
  W2      = sum over same set of Lambda(m)Lambda(n)*sqrt(mn)      [kernel weight that multiplies H(m)H(n)/n^0]
Plus also the "+" and "-" branches separately.
All exact (integer enumeration), no asymptotics.
"""
import numpy as np, math


def sieve_Lambda(X):
    """Lambda(n) for 1<=n<=X (float array), via smallest-prime-factor sieve."""
    X = int(X)
    Lam = np.zeros(X + 1)
    spf = np.zeros(X + 1, dtype=np.int64)
    for i in range(2, X + 1):
        if spf[i] == 0:
            spf[i::i] = i
    # Lambda(p^a) = log p, Lambda(n)=0 for n not a prime power
    for p in np.unique(spf[2:]) if X >= 2 else []:
        p = int(p)
        if p == 0:
            continue
        pk = p
        while pk <= X:
            Lam[pk] = math.log(p)
            pk *= p
    return Lam


def coprime_mask(X, N):
    m = np.arange(X + 1)
    g = np.gcd(m, N)
    return (g == 1)


def count_pairs(X, N, Lam=None, cop=None):
    """Exact counts and weighted sums. Returns dict."""
    X = int(X)
    if cop is None:
        cop = coprime_mask(X, N)
    if Lam is None:
        Lam = sieve_Lambda(X)
    cnt_plus = 0; cnt_minus = 0
    w1p = 0.0; w1m = 0.0; w2p = 0.0; w2m = 0.0
    mm = np.arange(1, X + 1)
    # minus branch: m + n = k N,  m != n automatic for odd k; for even k m=n= kN/2 excluded
    kmax = (2 * X) // N
    for k in range(1, kmax + 1):
        lo = max(1, k * N - X)
        hi = min(X, k * N - 1)
        if hi < lo:
            continue
        m = mm[lo - 1:hi]
        ok = cop[lo:hi + 1]
        # exclude m = n  <=> 2m = kN
        if (k * N) % 2 == 0:
            ok = ok & (m != (k * N) // 2)
        nn = k * N - m
        sel = ok
        cnt_minus += int(sel.sum())
        if sel.any():
            b = Lam[m[sel]] * Lam[nn[sel]] / np.sqrt(m[sel].astype(float) * nn[sel])
            w1m += float(b.sum())
            w2m += float((b * m[sel].astype(float) * nn[sel]).sum())
    # plus branch: n - m = k N, k>=1
    kmaxp = X // N
    for k in range(1, kmaxp + 1):
        hi = X - k * N
        if hi < 1:
            continue
        m = mm[0:hi]
        ok = cop[1:hi + 1]
        cnt_plus += int(ok.sum())
        if ok.any():
            nn = m + k * N
            b = Lam[m[ok]] * Lam[nn[ok]] / np.sqrt(m[ok].astype(float) * nn[ok])
            w1p += float(b.sum())
            w2p += float((b * m[ok].astype(float) * nn[ok]).sum())
    return dict(X=X, cnt_plus=cnt_plus, cnt_minus=cnt_minus, C=cnt_plus + cnt_minus,
                W1_plus=w1p, W1_minus=w1m, W1=w1p + w1m,
                W2_plus=w2p, W2_minus=w2m, W2=w2p + w2m)
