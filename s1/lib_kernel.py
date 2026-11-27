"""s1/lib_kernel.py -- exact arithmetic kernel for the band-limited (P-D) quadratic form.

Key identity (derived in report.md): for h(s) = sum_k psi_k e^{xi_k s} on the contour
(t-direction frequency support |xi|<=Xi), define
    G(t) = sum_sigma int_{-Xi}^{t} conj(psi(xi)) e^{(1+2 sigma) xi} dxi
    H(n) = 2 pi n G(-log n).
Then  <(P_N - D_N) h,h> = (2 pi)^2 sum_{pairs} Lambda(m)Lambda(n) sqrt(mn) G(-log m) conj(G(-log n)) eps
with eps=+1 for m=n (mod N), -1 for m=-n (mod N), and the band condition |log n|<=Xi makes
G(-log n)=0 for n>e^Xi.

So Q = psi^H K psi with K_{kl} = (2 pi)^2 phi(xi_k) phi(xi_l) W(xi_k,xi_l),
phi(xi) = e^{(1+2a)xi}+e^{(1+2b)xi}, and W(xi,xi') = sum over pairs with m<e^{-xi}, n<e^{-xi'} of
Lambda(m)Lambda(n) sqrt(mn) eps.
Norm: ||h||^2 = 2 pi sum_sigma int |psi|^2 e^{2 sigma xi} dxi  (continuum), or 2T * ... on the torus.
"""
import numpy as np, math


def lambdas(X):
    """Lambda(n) for n<=X via SPF sieve."""
    X = int(X)
    Lam = np.zeros(X + 1)
    spf = np.zeros(X + 1, dtype=np.int64)
    for i in range(2, X + 1):
        if spf[i] == 0:
            spf[i::i] = i
    for p in np.unique(spf[2:]):
        p = int(p)
        pk = p
        while pk <= X:
            Lam[pk] = math.log(p)
            pk *= p
    return Lam


def family_prefix(N, X, Lam):
    """prefix sums of w(m)=Lambda(m)Lambda(n)sqrt(m n) along the resonant families.
    minus: n = kN - m,  m = 1..kN-1  (k=1..2X//N)
    plus : n = m + kN,  m = 1..X-kN  (k=1..X//N)
    Returns list of (kind, k, pref_minus/plus array)."""
    out = []
    kmax_m = (2 * X) // N
    for k in range(1, kmax_m + 1):
        L = k * N
        m = np.arange(1, L)
        n = L - m
        w = Lam[m] * Lam[n] * np.sqrt(m.astype(float) * n.astype(float))
        pref = np.concatenate([[0.0], np.cumsum(w)])
        out.append(('m', k, pref))
    kmax_p = X // N
    for k in range(1, kmax_p + 1):
        hi = X - k * N
        if hi < 1:
            continue
        m = np.arange(1, hi + 1)
        n = m + k * N
        w = Lam[m] * Lam[n] * np.sqrt(m.astype(float) * n.astype(float))
        pref = np.concatenate([[0.0], np.cumsum(w)])
        out.append(('p', k, pref))
    return out


def W_kernel(xi, fams, N, sign=True):
    """W[i,j] = sum_{pairs: m<e^{-xi_i}, n<e^{-xi_j}} Lambda(m)Lambda(n)sqrt(mn) eps."""
    xi = np.asarray(xi, float)
    M = np.exp(-xi)                      # cutoffs (may be huge)
    G = len(xi)
    W = np.zeros((G, G))
    sgn = -1.0 if sign else 1.0     # minus branch carries eps=-1
    for kind, k, pref in fams:
        L = k * N
        nmax = len(pref) - 1           # largest m index in this family
        for i in range(G):
            Mi = M[i]
            hiI = int(min(nmax, math.ceil(Mi) - 1))
            if hiI < 1:
                continue
            if kind == 'm':            # n = L - m,  need m > L - M_j
                loJ = np.maximum(1, np.floor(L - M) + 1).astype(np.int64)
            else:                      # n = m + kN, need m < M_j - kN
                lo = np.ones(G, dtype=np.int64)
                hiJ = np.floor(M - L).astype(np.int64)
                loJ = lo
                hi_v = np.minimum(hiI, hiJ)
                val = np.where(hi_v >= 1, pref[np.clip(hi_v + 1, 0, nmax)] - pref[0], 0.0)
                W[i, :] += val
                continue
            hi_v = np.full(G, hiI, dtype=np.int64)
            ok = hi_v >= loJ
            v = np.where(ok, pref[np.clip(hi_v + 1, 0, nmax)] - pref[np.clip(loJ, 0, nmax)], 0.0)
            W[i, :] += sgn * v
    return W


def phi_vec(xi, alpha, beta):
    return np.exp((1 + 2 * alpha) * xi) + np.exp((1 + 2 * beta) * xi)


def norm_weight(xi, alpha, beta):
    return np.exp(2 * alpha * xi) + np.exp(2 * beta * xi)


def sharp_constant(N, Xi, alpha, beta, ngrid=241, sign=True):
    """max |Q|/||h||^2 over band-limited psi supported in [-Xi, 0] (continuum normalisation).
    K = (2pi)^2 phi phi' W ;  norm matrix G = 2 pi diag(e^{2a xi}+e^{2b xi}).
    Discretise xi on [-Xi,0] with midpoint rule; psi is a density on that interval."""
    X = int(math.floor(math.exp(Xi)))
    Lam = lambdas(2 * X + 2)      # families index up to kN-1 <= 2X-1; band cutoffs enforce m,n<=X
    fams = family_prefix(N, X, Lam)
    xi = np.linspace(-Xi, 0.0, ngrid)
    W = W_kernel(xi, fams, N, sign=sign)
    ph = phi_vec(xi, alpha, beta)
    K = (2 * np.pi) ** 2 * np.outer(ph, ph) * W
    K = 0.5 * (K + K.T)
    g = 2 * np.pi * norm_weight(xi, alpha, beta)
    # generalized eigen: K v = lam * diag(g) v  -> symmetric form  g^{-1/2} K g^{-1/2}
    hstep = (xi[1] - xi[0])
    gis = 1.0 / np.sqrt(g)
    A = (K * gis[:, None]) * gis[None, :]
    ev, evec = np.linalg.eigh(A)
    lam = ev[-1] * hstep        # Riemann-sum factor: continuum Rayleigh quotient
    psi = evec[:, -1] * gis
    return dict(lam=float(lam), lam_min=float(ev[0] * hstep), psi=psi, xi=xi, W=W, ev=ev, h=hstep)
