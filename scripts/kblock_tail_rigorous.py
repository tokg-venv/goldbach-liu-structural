#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
kblock_tail_rigorous.py

Rigorous treatment of the eta-scale expansion of the K-block quadratic form
and of its j-tail, for the Li-Liu / paper setup

    K_- (s,z) = B(1/2-s,s+z) + B(1/2-z,s+z) - B(1/2-s,1/2-z),
    S_N(w)    = sum_k Sfrak(kN) k^{-w} = Sfrak(N) zeta(w) P_N(w)   (continued),
    P_N(w)    = prod_{p>2, p no| N} (1 + p^{-w}/(p-2)) = sum_m b_m m^{-w},
    K_N(s,z)  = N^{-(s+z)} S_N(s+z) K_-(s,z),
    <K_N h,h> = int int_{Gamma_N^2} K_N(s,bar z) h(z) conj(h(s)) /((1+s)(1+bar z)) |ds||dz|.

Main identity proved in docs/archive/K-block-tail-rigorous.md (Theorem 1):

    <K_N h,h> = -Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_{l>=1} c_l F(N l / 2^{j+1}),

    c_l = sum_{n m = l} (-1)^{n-1} b_m,       F(A) = 2 I_1(A) - I_3(A),
    I_1(A) = int_0^inf x^{-1/2}(x+A)^{-1/2} L_x L_{x+A} dx,
    I_3(A) = int_0^A   x^{-1/2}(A-x)^{-1/2} L_x L_{A-x} dx,
    L_x    = sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-Xi}^{-log x} conj(hhat(xi)) e^{(1+2 sigma) xi} d xi.

The identity is *not* a formal rearrangement: the double series over (j,l) is not
absolutely summable against the contour, but it is the rho -> 1 limit of an
absolutely convergent Abel-regularised identity and the resulting j-series is
absolutely convergent (|inner_j| <= B(L_j)(sup|F|+TV(F)) = O(j)).

IMPORTANT BUG FIX relative to scripts/kblock_eta_check.py
---------------------------------------------------------
The c_l implemented there are wrong for p-powers with p odd and p no| N:
    c_{p^v} = 1 + 1/(p-2)  for *every* v >= 1   (not 1/(p-2) for v=2 and 0 for v>=3).
Also c_{p^v} = +1 for odd p | N (correct there) and c_{2^v} = -1 (correct).
The error is invisible in the Dirichlet check of that script because N=30, N=3000
have 2,3,5 | N, so the first affected prime is 7 and the missing contribution is
only sum_{p>=7} p^{-2w}.  Here the correct multiplicative coefficients are used and
checked against zeta/eta and against brute force.

Tail bound (Theorem 3 of the report).  Let S(l) = sum_{k<=l} c_k, B(l) = sum_{m<=l} b_m.
Then 0 <= S(l) <= B(l) <= C1 log(e l) with C1 an explicit constant (C1 = 4 is very
safe for N = 3000; asymptotically B(l) ~ 0.32 log l).  Abel summation gives, with
L_j = floor(2 e^Xi 2^{j+1}/N) and beta = 1 + log(2 e^Xi / N),

    |sum_{j>J} 2^{-(j+1)} inner_j| <= C1 (M_F + TV(F)) 2^{-(J+1)} [ (J+3) log 2 + beta ],

hence  |<K_N h,h>| <= |K^{(J)}| + Sfrak(N) * (that bound),  K^{(J)} = partial sum.

A sharper split (option --split K) computes the contributions of l <= L_J exactly
for the next K j-levels and only bounds the remainder, which improves the tail
constant by an order of magnitude.

Runtime: ~40 s for the default N=3000, W=1,2,4 table (numpy only).

Scope note.  The paper's statement with threshold e^Xi < N^2/2 is FALSE: Li-Liu's Riesz
vector v_N has t-frequency support with e^Xi = 2N/3 and K-block pairing -c_phi S(N) != 0
(see docs/archive/K-block-special-tests.md).  The eta expansion studied here is used in
this script for the low band e^Xi << N/2, where the numerics are consistent with exact
vanishing; that range is still open.  The script computes the eta partial sums and the
rigorous tail bounds of the report docs/archive/K-block-tail-rigorous.md.
"""
import sys, math, time, argparse
import numpy as np

# ----------------------------------------------------------------------------
C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354
SQRT2PI = math.sqrt(2.0 * math.pi)
C1_DEFAULT = 4.0          # B(x) <= C1 log(e x)  (explicit, safe; true asymptotics ~0.32)

# ----------------------------------------------------------------------------
# smooth compactly supported profile hhat and the step functionals L_x
# ----------------------------------------------------------------------------
def _tau_table(n=1 << 20):
    """tau(y) = int_0^y exp(-1/(u(1-u)))du / int_0^1 ..., y in [0,1]"""
    y = np.linspace(0.0, 1.0, n + 1)
    with np.errstate(divide='ignore', invalid='ignore'):
        g = np.exp(-1.0 / (y * (1.0 - y)))
    g[0] = 0.0
    g[-1] = 0.0
    h = 1.0 / n
    cum = np.zeros(n + 1)
    cum[2::2] = np.cumsum(h / 3.0 * (g[0:-2:2] + 4.0 * g[1:-1:2] + g[2::2]))
    cum[1::2] = cum[0:-1:2] + 0.5 * h * (g[0:-1:2] + g[1::2])
    return y, cum / cum[-1]


def _interp4(xg, yg, x):
    """4-point Lagrange interpolation on a uniform grid (vectorised)."""
    n = xg.size
    h = xg[1] - xg[0]
    t = (x - xg[0]) / h
    i = np.floor(t).astype(np.int64)
    i = np.clip(i, 1, n - 3)
    s = t - i
    xm1 = yg[i - 1]; x0 = yg[i]; x1 = yg[i + 1]; x2 = yg[i + 2]
    c0 = -s * (s - 1.0) * (s - 2.0) / 6.0
    c1 = (s + 1.0) * (s - 1.0) * (s - 2.0) / 2.0
    c2 = -(s + 1.0) * s * (s - 2.0) / 2.0
    c3 = (s + 1.0) * s * (s - 1.0) / 6.0
    return c0 * xm1 + c1 * x0 + c2 * x1 + c3 * x2


class Profile:
    """hhat(xi) = 1 on |xi|<=W-d, C-inf transition of width d, 0 beyond |xi|=W."""
    def __init__(self, W, d=0.15, nxi=1 << 21):
        self.W = float(W); self.d = float(d)
        self.xi = np.linspace(-W, W, nxi)
        ytab, tautab = _tau_table()
        ax = np.abs(self.xi)
        m = ax > W - d
        self.h = np.ones_like(self.xi)
        if np.any(m):
            self.h[m] = 1.0 - np.interp((ax[m] - (W - d)) / d, ytab, tautab)
        self._F = {}

    def Fsig(self, sigma):
        """cumulative integral int_{-W}^u hhat e^{(1+2 sigma) xi} d xi on the grid (Simpson)."""
        if sigma in self._F:
            return self._F[sigma]
        c = 1.0 + 2.0 * sigma
        f = self.h * np.exp(c * self.xi)
        n = f.size
        h = self.xi[1] - self.xi[0]
        cum = np.zeros(n)
        cum[2::2] = np.cumsum(h / 3.0 * (f[0:-2:2] + 4.0 * f[1:-1:2] + f[2::2]))
        cum[1::2] = cum[0:-1:2] + 0.5 * h * (f[0:-1:2] + f[1::2])
        self._F[sigma] = cum
        return cum

    def L(self, x, sigmas):
        """L_x = sqrt(2 pi) x sum_sigma int_{-Xi}^{-log x} hhat e^{(1+2 sigma) xi} d xi."""
        x = np.asarray(x, dtype=np.float64)
        out = np.zeros_like(x)
        mask = (x > 0.0) & (x < math.exp(self.W))
        if not np.any(mask):
            return out
        u = np.clip(-np.log(x[mask]), -self.W, self.W)
        val = np.zeros_like(u)
        for s in sigmas:
            val += _interp4(self.xi, self.Fsig(s), u)
        out[mask] = SQRT2PI * x[mask] * val
        return out


# ----------------------------------------------------------------------------
# I_1, I_3 and F = 2 I_1 - I_3  (absolutely convergent 1-d integrals)
# ----------------------------------------------------------------------------
def _gl(n):
    return np.polynomial.legendre.leggauss(n)


def I1(prof, A, sigmas, nq=96):
    """I_1(A) = int_0^inf x^{-1/2}(x+A)^{-1/2} L_x L_{x+A} dx
    via x = A sinh^2(w):  int_0^wm 2 L(A sinh^2 w) L(A cosh^2 w) dw,  cosh(wm)^2 = e^Xi/A."""
    A = np.asarray(A, dtype=np.float64)
    out = np.zeros_like(A)
    eW = math.exp(prof.W)
    good = (A > 0) & (A < eW)
    if not np.any(good):
        return out
    xg, wg = _gl(nq)
    s = 0.5 * (xg + 1.0); ws = 0.5 * wg
    aa = A[good]
    wm = np.arccosh(np.sqrt(eW / aa))
    w = wm[:, None] * s[None, :]
    sh = np.sinh(w); ch = np.cosh(w)
    val = 2.0 * prof.L(aa[:, None] * sh * sh, sigmas) * prof.L(aa[:, None] * ch * ch, sigmas)
    out[good] = (val @ ws) * wm
    return out


def I3(prof, A, sigmas, nq=96):
    """I_3(A) = int_0^A x^{-1/2}(A-x)^{-1/2} L_x L_{A-x} dx
    via x = A sin^2(theta):  2 int_0^{pi/2} L(A sin^2 t) L(A cos^2 t) dt."""
    A = np.asarray(A, dtype=np.float64)
    xg, wg = _gl(nq)
    # theta in [0, pi/2] (an earlier version used [0, pi] and returned 2*I3)
    th = 0.25 * math.pi * (xg + 1.0); wth = 0.25 * math.pi * wg
    X = A[:, None] * (np.sin(th) ** 2)[None, :]
    Y = A[:, None] * (np.cos(th) ** 2)[None, :]
    return 2.0 * ((prof.L(X, sigmas) * prof.L(Y, sigmas)) @ wth)


def Ffun(prof, A, sigmas, nq=96):
    A = np.asarray(A, dtype=np.float64)
    return 2.0 * I1(prof, A, sigmas, nq) - I3(prof, A, sigmas, nq)


def F_fft(prof, sigmas, M=1 << 20):
    """F on a uniform grid in A via two FFTs (I_1 = correlation, I_3 = convolution
    of g(x)=x^{-1/2}L_x).  Returns (grid A, F)."""
    eW = math.exp(prof.W)
    h = 2.0 * eW / (M - 1)
    x = np.arange(M) * h
    mask = (x > 0.0) & (x < eW)
    g = np.zeros(M)
    g[mask] = prof.L(x[mask], sigmas) / np.sqrt(x[mask])
    nfft = 1
    while nfft < 2 * M:
        nfft *= 2
    G = np.fft.rfft(g, nfft)
    I3g = np.fft.irfft(G * G, nfft)[:M] * h
    corr = np.fft.irfft(np.conj(G) * G, nfft)[:M] * h
    return x, 2.0 * corr - I3g


# ----------------------------------------------------------------------------
# arithmetic:  Sfrak(N), b_m, c_l  (correct local factors!)
# ----------------------------------------------------------------------------
def primes_upto(n):
    if n < 2:
        return np.array([], dtype=np.int64)
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    return np.nonzero(sieve)[0].astype(np.int64)


def singular_series(N, primes):
    val = 2.0 * C2
    for p in primes:
        p = int(p)
        if p > 2 and N % p == 0:
            val *= (p - 1.0) / (p - 2.0)
    return val


def c_coeffs(Lmax, N):
    """c_l = sum_{n m = l} (-1)^{n-1} b_m.  c is multiplicative with local factors
         c_{2^v}  = -1                       (v >= 1)
         c_{p^v}  = +1                       (p odd, p | N, v >= 1)
         c_{p^v}  = 1 + 1/(p-2)              (p odd, p no| N, v >= 1)
    (The last line holds for *all* v >= 1 -- this is the bug in kblock_eta_check.py.)"""
    c = np.ones(Lmax + 1, dtype=np.float64)
    c[0] = 0.0
    if Lmax < 2:
        return c
    spf = np.zeros(Lmax + 1, dtype=np.int32)
    for p in range(2, int(Lmax ** 0.5) + 1):
        if spf[p] == 0:
            idx = np.arange(p * p, Lmax + 1, p)
            sel = spf[idx] == 0
            spf[idx[sel]] = p
    for l in range(2, Lmax + 1):
        if spf[l] == 0:
            spf[l] = l
    for l in range(2, Lmax + 1):
        p = int(spf[l]); m = l; v = 0
        while m % p == 0:
            m //= p; v += 1
        if p == 2:
            loc = -1.0
        elif N % p == 0:
            loc = 1.0
        else:
            loc = 1.0 + 1.0 / (p - 2.0)
        c[l] = c[m] * loc
    return c


def validate_c(c, N, primes, w=2.0):
    """Dirichlet check sum_l c_l l^{-w} = eta(w) P_N(w) for Re w > 1."""
    l = np.arange(1, c.size, dtype=np.float64)
    lhs = float(np.dot(c[1:], l ** (-w)))
    # eta=(1-2^{1-w})zeta(w); zeta by Euler-Maclaurin (pure numpy)
    s = complex(w, 0.0)
    # zeta(w) for w>1 via sum + tail
    K = 200000
    nn = np.arange(1, K + 1, dtype=np.float64)
    z = complex(np.sum(nn ** (-w)))
    z += complex(K ** (1.0 - w) / (w - 1.0) - 0.5 * K ** (-w))
    eta = (1.0 - 2.0 ** (1.0 - w)) * z
    logP = 0.0
    for p in primes:
        p = int(p)
        if p > 2 and N % p != 0:
            logP += math.log1p(p ** (-w) / (p - 2.0))
    rhs = eta.real * math.exp(logP)
    return lhs, rhs, abs(lhs - rhs) / abs(rhs)


# ----------------------------------------------------------------------------
# eta-scale sums and the rigorous j-tail bound
# ----------------------------------------------------------------------------
def eta_partials(N, W, Jmax, M=1 << 20, verbose=True):
    alpha = 1.0 / math.log(N); beta = 0.125
    sig = (alpha, beta)
    eW = math.exp(W)
    Sfrak = singular_series(N, primes_upto(max(N, 1000)))
    Lneed = int(math.floor(2.0 * eW * (2.0 ** (Jmax + 1)) / N)) + 2
    t0 = time.time()
    c = c_coeffs(Lneed, N)
    if verbose:
        print("  c_l sieve L<=%d (%.1fs)" % (Lneed, time.time() - t0))
    prof = Profile(W)
    t0 = time.time()
    xg, Fg = F_fft(prof, sig, M)
    if verbose:
        print("  F on uniform grid M=%d (%.1fs); F(0)=%.6f" % (M, time.time() - t0, Fg[0]))
    parts = np.zeros(Jmax + 1)
    inners = np.zeros(Jmax + 1)
    for j in range(Jmax + 1):
        L = int(math.floor(2.0 * eW * (2.0 ** (j + 1)) / N))
        if L < 1:
            continue
        L = min(L, Lneed)
        A = N * np.arange(1, L + 1, dtype=np.float64) / (2.0 ** (j + 1))
        inner = float(np.dot(c[1:L + 1], _interp4(xg, Fg, A)))
        inners[j] = inner
        parts[j] = -Sfrak * (2.0 ** (-(j + 1))) * inner
    M_F = float(np.max(np.abs(Fg)))
    TV = float(np.sum(np.abs(np.diff(Fg))))
    return dict(N=N, W=W, Jmax=Jmax, parts=parts, inners=inners, M_F=M_F, TV=TV,
                Sfrak=Sfrak, Lneed=Lneed, xg=xg, Fg=Fg, prof=prof, sig=sig)


def tail_bound_basic(N, W, J, M_F, TV, Sfrak, C1=C1_DEFAULT):
    """|sum_{j>J} 2^{-(j+1)} inner_j| <= C1 (M_F+TV) 2^{-(J+1)}[(J+3)log2+beta]."""
    beta = 1.0 + math.log(2.0 * math.exp(W) / N)
    return C1 * (M_F + TV) * (2.0 ** (-(J + 1))) * ((J + 3) * math.log(2.0) + beta)


def tail_bound_split(res, J, K=3, C1=C1_DEFAULT):
    """Sharper: compute the l<=L_J part exactly for j=J+1..J+K, bound the rest
    with the total variation of F on the remaining interval."""
    eW = math.exp(res['W']); N = res['N']; Sfrak = res['Sfrak']
    xg, Fg = res['xg'], res['Fg']
    h = xg[1] - xg[0]
    # total variation from the right: cumTV[i] = sum_{k>=i} |F_{k+1}-F_k|
    dF = np.abs(np.diff(Fg))
    cumTV = np.concatenate([np.cumsum(dF[::-1])[::-1], [0.0]])
    c = c_coeffs(res['Lneed'], N)  # already sieved; cheap re-sieve
    L0 = int(math.floor(2.0 * eW * (2.0 ** (J + 1)) / N))
    L0 = min(L0, res['Lneed'])
    tot = 0.0
    for j in range(J + 1, J + K + 1):
        delta = N / 2.0 ** (j + 1)
        L = int(math.floor(2.0 * eW / delta))
        # exact partial sum over l <= L0
        A = delta * np.arange(1, L0 + 1, dtype=np.float64)
        Pj = float(np.dot(c[1:L0 + 1], _interp4(xg, Fg, A)))
        # bound on the remainder l in (L0, L]
        Bsup = C1 * math.log(math.e * max(L, 2))
        a_min = delta * (L0 + 1)
        i0 = int(np.searchsorted(xg, a_min))
        i0 = min(i0, xg.size - 1)
        TV_sub = cumTV[i0]
        famin = abs(float(_interp4(xg, Fg, np.array([a_min]))[0]))
        famax = abs(float(_interp4(xg, Fg, np.array([min(delta * L, 2.0 * eW - 1e-12)]))[0]))
        Rj = Bsup * (famin + famax + TV_sub)
        tot += 2.0 ** (-(j + 1)) * (abs(Pj) + Rj)
    tot += tail_bound_basic(N, res['W'], J + K, res['M_F'], res['TV'], Sfrak, C1)
    return tot


def report(W, Jmax, K=3, C1=C1_DEFAULT, verbose=True):
    res = eta_partials(3000, W, Jmax, verbose=verbose)
    parts = res['parts']
    Ksum = float(np.sum(parts))
    J = Jmax
    tbasic = tail_bound_basic(3000, W, J, res['M_F'], res['TV'], res['Sfrak'], C1)
    try:
        tsplit = tail_bound_split(res, J, K=K, C1=C1)
    except Exception:
        tsplit = tbasic
    # heuristic extrapolation: inner_j is asymptotically affine in j,
    # inner_j = C j + D, hence sum_{j>J} 2^{-(j+1)} inner_j = 2^{-(J+1)}[C(J+2)+D].
    nz = np.nonzero(parts)[0]
    ratio = float(parts[nz[-1]] / parts[nz[-2]]) if nz.size >= 2 else 0.0
    inner = res['inners']
    if nz.size >= 2:
        j1, j2 = int(nz[-2]), int(nz[-1])
        Cfit = (inner[j2] - inner[j1]) / float(j2 - j1)
        Dfit = inner[j1] - Cfit * j1
        tail_asym = 2.0 ** (-(J + 1)) * (Cfit * (J + 2) + Dfit)
        lim_est = Ksum - res['Sfrak'] * tail_asym
    else:
        Cfit = Dfit = 0.0
        lim_est = float('nan')
    print("-" * 78)
    print("W=%.2f  e^W=%.4f  N=3000   (e^W/(N/2)=%.3f)" % (W, math.exp(W), 2.0 * math.exp(W) / 3000))
    print("  K^(%d) = %.10e      ||h||^2 not needed for the bound" % (Jmax, Ksum))
    print("  sup|F|=%.6f  TV(F)=%.6f  Sfrak(N)=%.9f" % (res['M_F'], res['TV'], res['Sfrak']))
    print("  last terms: " + " ".join("% .3e" % p for p in parts[nz[-5:]]))
    print("  term ratio r=%.4f   affine-tail extrapolation (heuristic) = %.3e" % (ratio, lim_est))
    print("  rigorous Abel tail bound  T_J = %.3e" % tbasic)
    print("  sharper split tail bound  T_J = %.3e (K=%d)" % (tsplit, K))
    print("  ==> |<K_N h,h>| <= |K^(J)| + Sfrak*T_J = %.3e" % (abs(Ksum) + res['Sfrak'] * tsplit))
    print("  ==> interval [%.3e, %.3e]   contains 0: %s"
          % (Ksum - res['Sfrak'] * tsplit, Ksum + res['Sfrak'] * tsplit,
             "YES" if abs(Ksum) <= res['Sfrak'] * tsplit else "NO"))
    return dict(W=W, J=Jmax, value=Ksum, M_F=res['M_F'], TV=res['TV'],
                Sfrak=res['Sfrak'], tail_basic=tbasic, tail_split=tsplit,
                ratio=ratio, lim_est=lim_est, parts=parts)


def threshold_scan(Wlist, Jmax):
    print("=" * 78)
    print("Threshold scan (N=3000, e^W vs N/2=1500): partial sums K^(J)")
    print("=" * 78)
    for W in Wlist:
        res = eta_partials(3000, W, Jmax, verbose=False)
        print("  W=%5.2f e^W=%9.1f  K^(%d)=% .4e" %
              (W, math.exp(W), Jmax, float(np.sum(res['parts']))))
    print("  Interpretation: e^W < N/2 -> K^(J) decays geometrically to 0;")
    print("  e^W > N/2 -> K^(J) converges to a nonzero limit (flat onset at the edge).")


# ----------------------------------------------------------------------------
if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--main", action="store_true")
    ap.add_argument("--scan", action="store_true")
    ap.add_argument("--C1", type=float, default=C1_DEFAULT)
    ap.add_argument("--K", type=int, default=3)
    args = ap.parse_args()
    if not args.scan:
        print("=" * 78)
        print("eta-scale K-block: partial sums and rigorous j-tail bounds")
        print("N=3000, alpha=1/log N, beta=1/8, Gamma_N = {alpha+it} U {beta+it}")
        print("=" * 78)
        # validate the corrected c_l
        pp = primes_upto(200000)
        cchk = c_coeffs(200000, 3000)
        lhs, rhs, rel = validate_c(cchk, 3000, pp, 2.0)
        print("c_l Dirichlet check at w=2: sum c_l l^-2 = %.10f, eta*P_N = %.10f (rel %.2e)"
              % (lhs, rhs, rel))
        print("local factors: c_{2^v}=-1, c_{p^v}=+1 (p|N odd), c_{p^v}=1+1/(p-2) (p no| N odd)")
        rows = []
        Js = {1.0: 32, 2.0: 30, 4.0: 28}
        for W in (1.0, 2.0, 4.0):
            rows.append(report(W, Js[W], K=args.K, C1=args.C1))
        print("=" * 78)
        print("SUMMARY")
        print("=" * 78)
        print("%6s %5s %14s %14s %14s %14s" % ("W", "J", "K^(J)", "tail_basic", "tail_split", "|K|<=Sfrak*tail"))
        for r in rows:
            print("%6.2f %5d %14.4e %14.4e %14.4e %14.4e"
                  % (r['W'], r['J'], r['value'], r['tail_basic'], r['tail_split'],
                     abs(r['value']) + r['Sfrak'] * r['tail_split']))
    if args.scan:
        threshold_scan((1.0, 3.0, 5.0, 7.0, 7.3, 7.4, 7.5, 7.6, 8.0, 9.0), 22)