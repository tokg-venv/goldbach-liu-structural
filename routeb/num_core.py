"""routeb/num_core.py -- batched model quantities for the Li-Liu residual operator T_N.

Provides:
  zeta_derivs(w)   : zeta, zeta', zeta'' (vectorised Euler-Maclaurin, machine precision)
  Psi2(s)          : (log zeta)''(s)  = zeta''/zeta - (zeta'/zeta)^2
  D_batch(w, N)    : D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w}   (Re w > 0, analytic continuation)
  logPN_batch(w,N) : log P_N(w) using the ll_core Euler product + PNT tail (optionally longer prime list)
  K_fact(...)      : K_N(s,z) in the (2.12) factor form
All batched functions accept complex numpy arrays.
"""
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import numpy as np
from scipy.special import gamma as GammaC, exp1
import ll_core as lc

_B = lc._B

# ---------------------------------------------------------------- complex digamma / trigamma
def digamma_c(z, M=16, K=12):
    """psi(z) for complex z: recurrence + Bernoulli asymptotic (machine precision for |z|>~1e-2)."""
    z = np.asarray(z, dtype=np.complex128)
    zz = z + M
    out = np.log(zz) - 0.5 / zz
    zi = 1.0 / zz
    z2 = zi * zi
    pw = z2.copy()
    for j in range(1, K + 1):
        out = out - float(_B[2 * j]) / (2 * j) * pw
        pw = pw * z2
    for n in range(M):
        out = out - 1.0 / (z + n)
    return out

def trigamma_c(z, M=16, K=12):
    """psi'(z) for complex z."""
    z = np.asarray(z, dtype=np.complex128)
    zz = z + M
    zi = 1.0 / zz
    out = zi + 0.5 * zi * zi
    z2 = zi * zi
    pw = z2 * zi
    for j in range(1, K + 1):
        out = out + float(_B[2 * j]) * pw
        pw = pw * z2
    for n in range(M):
        out = out + 1.0 / ((z + n) ** 2)
    return out


# ---------------------------------------------------------------- zeta + derivatives
def zeta_derivs(w, Nn=64, K=20, adaptive=True):
    """Vectorised zeta(w), zeta'(w), zeta''(w) via Euler-Maclaurin (ll_core.hurwitz scheme,
    differentiated analytically w.r.t. s).  Nn is raised automatically when |w| is large."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    if adaptive and len(w):
        need = int(0.36 * float(np.max(np.abs(w)))) + 14
        Nn = max(Nn, need)
    M = float(Nn + 1)
    L = math.log(M)
    n = np.arange(1, Nn + 1, dtype=float)
    logs = np.log(n)
    E = np.exp(-np.outer(w, logs))
    T1 = E.sum(axis=1)
    T1p = -(E * logs).sum(axis=1)
    T1pp = (E * logs * logs).sum(axis=1)
    u = w - 1.0
    Mw = np.exp(-L * w)
    T2 = M * Mw / u
    a = -L - 1.0 / u
    T2p = T2 * a
    T2pp = T2 * (a * a + 1.0 / (u * u))
    T3 = 0.5 * Mw
    T3p = -0.5 * L * Mw
    T3pp = 0.5 * L * L * Mw
    z = T1 + T2 + T3
    zp = T1p + T2p + T3p
    zpp = T1pp + T2pp + T3pp
    # Bernoulli terms: Q_k = C_k (w)_{2k-1} M^{-w-2k+1},  vectorised over k
    kk = np.arange(1, K+1)
    m2 = (2*kk - 1).astype(float)
    W = w[:, None] + m2[None, :]
    Ck = np.array([float(_B[2*k])/math.factorial(2*k) for k in kk])
    P = np.ones_like(W)
    P[:, 0] = w
    for k in range(2, K+1):
        P[:, k-1] = P[:, k-2]*(w + (2*k-3))*(w + (2*k-2))
    Q = Ck[None, :]*P*np.exp(-W*L)
    z = z + Q.sum(axis=1)
    # psi / psi' are only needed where Q is non-negligible (Q decays geometrically in k)
    kpsi = min(K, 8)
    A = np.zeros((len(w), kpsi), dtype=np.complex128)
    psi_w = digamma_c(w)[:, None]
    tri_w = trigamma_c(w)[:, None]
    A = digamma_c(W[:, :kpsi]) - psi_w - L
    zp = zp + (Q[:, :kpsi]*A).sum(axis=1)
    zpp = zpp + (Q[:, :kpsi]*(A*A + trigamma_c(W[:, :kpsi]) - tri_w)).sum(axis=1)
    return z, zp, zpp

def Psi2(s):
    """(log zeta)''(s) for complex s (Re s > 1 is where the Dirichlet series lives)."""
    z, zp, zpp = zeta_derivs(s)
    return zpp / z - (zp / z) ** 2

def D_batch(w, N):
    """D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w}, analytic continuation, batched."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    out = np.zeros_like(w)
    for m in range(1, len(lc.C_COEFF) + 1):
        c = lc.C_COEFF[m - 1]
        if c == 0:
            continue
        sv = m * (1.0 + w)
        if m == 1:
            z, zp, zpp = zeta_derivs(sv, Nn=64, K=20)
        else:
            z, zp, zpp = zeta_derivs(sv, Nn=14, K=12)
        out += c * (zpp / z - (zp / z) ** 2)
    return out - lc._rm_small_primes(w, N)

# ---------------------------------------------------------------- P_N(w)
_PR_BIG = None
_X_BIG = None
def _big_prime_data(X):
    global _PR_BIG, _X_BIG, _LBIG
    _PR_BIG = lc.primes_upto(int(X))
    _PR_BIG = _PR_BIG[_PR_BIG > 2].astype(float)
    _X_BIG = float(X)
    _LBIG = np.log(_X_BIG)

def tail_int_batch(w, X, npts=2000):
    """X^{-w} int_0^inf e^{-wv}/(log X + v) dv = E_1(w log X)   (exact form of the PNT tail
    used by ll_core._tail_int, which truncates the integral at V=40/Re(w))."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    return exp1(w * math.log(X))

def logPN_batch(w, N, X=3.0e5, primes=None, LPR=None):
    """log P_N(w) = sum_{p>2,p nmid N} log(1+p^{-w}/(p-2)) + tail(w) - tail(2w)/2."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    if primes is None:
        primes = lc._PR_XP_o.astype(float)
        X = lc._XP
    if LPR is None:
        LPR = np.log(primes)
    keep = (N % primes.astype(np.int64)) != 0
    p = primes[keep]
    lp = LPR[keep]
    tot = np.zeros(len(w), dtype=np.complex128)
    step = 512
    for i0 in range(0, len(w), step):
        wc = w[i0:i0 + step]
        acc = np.zeros(len(wc), dtype=np.complex128)
        for j0 in range(0, len(p), 2048):
            pp = p[j0:j0 + 2048]
            x = pp[None, :] ** (-wc[:, None]) / (pp[None, :] - 2.0)
            acc += np.log1p(x).sum(axis=1)
        tot[i0:i0 + step] = acc
    return tot + tail_int_batch(w, X) - 0.5 * tail_int_batch(2.0 * w, X)

def P_N_batch(w, N, **kw):
    return np.exp(logPN_batch(w, N, **kw))

# ---------------------------------------------------------------- K_N (2.12 factor form)
def X1(u):
    return GammaC(0.75 - u / 2.0) / GammaC(0.75 + u / 2.0)

def K_fact(s, z, SN, N, PN):
    """K_N(s,z) via (2.12): S(N)(pi/N)^{s+z} P_N(s+z) zeta(1-s-z) X1(s)X1(z)."""
    w = s + z
    return SN * np.exp(w * math.log(math.pi / N)) * PN * lc.zeta_c(1 - w) * X1(s) * X1(z)

# ---------------------------------------------------------------- accurate log P_N (analytic)
def _mobius_upto(n):
    return np.array([lc._mu(l) for l in range(1, n+1)])

def prime_zeta(s, lmax=None):
    """P(s) = sum_p p^{-s} for Re s > 1, via  P(s) = sum_l mu(l) log zeta(l s)/l.
    Truncation: |term_l| ~ 2^{-l Re s}/l."""
    s = np.atleast_1d(np.asarray(s, dtype=np.complex128))
    rs = max(float(np.min(s.real)), 1.0 + 1e-12)
    if lmax is None:
        lmax = max(6, int(4.6/(rs*0.30103)) + 1)     # 2^{-L Re s}/L < ~1e-6
    tot = np.zeros(len(s), dtype=np.complex128)
    mu = _mobius_upto(lmax)
    for l in range(1, lmax+1):
        if mu[l-1] == 0:
            continue
        if l == 1:
            z, _, _ = zeta_derivs(l*s, adaptive=True)
        else:
            z, _, _ = zeta_derivs(l*s, Nn=100, K=20, adaptive=False)
        tot += (mu[l-1]/l)*np.log(z)
    return tot

_PCACHE = {}
def _small_primes(P0):
    key = ('p', P0)
    if key not in _PCACHE:
        pr = lc.primes_upto(int(P0))
        pr = pr[pr > 2].astype(float)
        _PCACHE[key] = pr
    return _PCACHE[key]

def logPN_analytic(w, N, P0=3000.0):
    """Accurate log P_N(w) = sum_{p>2,p nmid N} log(1+p^{-w}/(p-2)) for Re w > 0.

    log P_N(w) = sum_{2<p<=P0} log(1+x_p)  +  [P(1+w) - sum_{p<=P0} p^{-1-w}]  +  O(3e-5),
    x_p = p^{-w}/(p-2),  P(s) = sum_p p^{-s}  (Mobius series, exact for Re s > 1).
    The O(3e-5) is 2*sum_{p>P0}p^{-2-w} - (1/2)sum_{p>P0}p^{-2-2w} (P0=3000)."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    p = _small_primes(P0)
    n = len(w)
    exact = np.zeros(n, dtype=np.complex128)
    S1 = np.zeros(n, dtype=np.complex128)
    step = 4096
    for i0 in range(0, n, step):
        wc = w[i0:i0+step]
        acc = np.zeros(len(wc), dtype=np.complex128)
        s1 = np.zeros(len(wc), dtype=np.complex128)
        for pv in p:
            x = pv**(-wc)
            acc += np.log1p(x/(pv-2.0))
            s1 += x/pv
        exact[i0:i0+step] = acc; S1[i0:i0+step] = s1
    S1 = S1 + 2.0**(-(1.0+w))          # P(s) includes p=2
    out = exact + (prime_zeta(1.0+w) - S1)
    # remove primes q | N (q odd; p=2 already excluded from the product)
    q = int(N); odd = []
    d = 3
    while d*d <= q:
        if q % d == 0:
            while q % d == 0: q //= d
            odd.append(float(d))
        d += 2
    if q > 2: odd.append(float(q))
    for qv in odd:
        out = out - np.log1p(qv**(-w)/(qv-2.0))
    return out