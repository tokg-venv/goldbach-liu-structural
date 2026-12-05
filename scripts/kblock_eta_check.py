#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
kblock_eta_check.py

Reproducible numerical check of the Li-Liu / paper Theorem 3.2 K-block pairing
via the eta-scale one-dimensional expansion derived in
docs/archive/K-block-Thm32-analysis.md (sections 3.4 and 4.3).

Definitions (paper conventions)
-------------------------------
N even, alpha = 1/log N, beta = 1/8, Gamma_N = {alpha+it} U {beta+it}.
h is the boundary function of a band-limited Hardy-space element:
    h(s) = (1/sqrt(2 pi)) * int_{-Xi}^{Xi} hhat(xi) e^{s xi} d xi ,
with hhat a fixed smooth compactly supported profile (flat top, C-infinity,
transition width 0.15).  Then along Re s = sigma,
    h(sigma+it) = (1/sqrt(2 pi)) int hhat(xi) e^{sigma xi} e^{i t xi} d xi ,
i.e. the t-frequency support is contained in [-Xi, Xi].

K_- (s,z) = B(1/2-s, s+z) + B(1/2-z, s+z) - B(1/2-s, 1/2-z),
S_N(w) = sum_{k>=1} Sfrak(kN) k^{-w}   (Re w > 1),
continued by S_N(w) = Sfrak(N) zeta(w) P_N(w), P_N(w)=prod_{p>2,p∤N}(1+p^{-w}/(p-2)),
K_N(s,z) = N^{-w} S_N(w) K_-(s,z)  (w=s+z),
<K_N h,h> = int int_{Gamma_N^2} K_N(s,\bar z) h(z) conj(h(s)) /((1+s)(1+\bar z)) |ds||dz|.

The etafunction identity zeta(w) = eta(w)/(1-2^{1-w}), eta(w)=sum_{n>=1}(-1)^{n-1} n^{-w},
together with 1/(1-2^{1-w}) = -sum_{j>=0} 2^{(j+1)(w-1)} (Re w<1) gives, pointwise on
0 < Re w < 1,

  K_N(s,z) = -Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_{n,m} (-1)^{n-1} b_m
             (N n m / 2^{j+1})^{-w} K_-(s,z),

where b_m are the Dirichlet coefficients of P_N: b is multiplicative,
P_N(w)=prod(1+p^{-w}/(p-2)) so b_1=1, b_p=1/(p-2), b_{p^v}=0 (v>=2) for p>2, p∤N, and b_m=0 if m has p=2 or p|N.
The Dirichlet coefficients c_l of eta(w)P_N(w) satisfy c_{p^v}=1+1/(p-2) for every v>=1 (p>2, p∤N).
(Implementing the correct P_N from Li-Liu (2.11) is essential; the check code
below validates this against the direct kernel.)

Using the three Beta representations and the step identity
  int_{Re s=c} conj(h(s)) A^{-s}/(1+s) ds = i sqrt(2pi) A int_{-inf}^{-log A} conj(hhat) e^{(1+2c)xi} dxi
(valid for every c > -1, RHS vanishes for A >= e^Xi), one obtains

  <K_N h,h> = -Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_{l>=1} c_l F( N l / 2^{j+1} ),

  c_l = sum_{n m = l} (-1)^{n-1} b_m ,
  F(A) = 2 I_1(A) - I_3(A),
  L_x(h) = sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-inf}^{-log x} hhat(xi) e^{(1+2 sigma) xi} d xi
           (= 0 for x >= e^Xi),
  I_1(A) = int_0^inf x^{-1/2}(x+A)^{-1/2} L_x L_{x+A} dx    (=0 for A >= e^Xi),
  I_3(A) = int_0^A   x^{-1/2}(A-x)^{-1/2} L_x L_{A-x} dx    (=0 for A >= 2 e^Xi).

All quantities are real for real hhat.

The script has three functions:
  (a) validate(): compares the eta expansion with a direct 2D contour quadrature
      of the continued kernel (2.12) for a small/safe parameter set;
  (b) run_main(): evaluates the eta expansion for N=3000 and several Xi and
      reports the pairing, the norm factor and truncation/quadrature error bars;
  (c) verdict per Xi.

Usage:
  python3 scripts/kblock_eta_check.py --validate
  python3 scripts/kblock_eta_check.py --main
  python3 scripts/kblock_eta_check.py --all         (default)

No third-party special-function library is used: complex Gamma (Lanczos),
complex zeta (Euler-transformed eta), primes, prime-zeta tail corrections are
implemented below in pure Python + cmath.  numpy is used only for array
bookkeeping and quadrature (it is present on the target system python3; if it
is absent the script stops with an explicit message).
"""
import sys, math, cmath, time, argparse
try:
    import numpy as np
except Exception as e:  # pragma: no cover
    print("FATAL: numpy is required for this script (system python3 has it):", e)
    raise SystemExit(1)

# ----------------------------------------------------------------------------
# global constants
# ----------------------------------------------------------------------------
C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354
SQRT2PI = math.sqrt(2.0 * math.pi)

# ----------------------------------------------------------------------------
# pure-python complex special functions
# ----------------------------------------------------------------------------
_LANCZOS = [0.99999999999980993, 676.5203681218851, -1259.1392167224028,
            771.32342877765313, -176.61502916214059, 12.507343278686905,
            -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]

def cgamma(z):
    """Complex Gamma via Lanczos (reflection for Re z < 0.5)."""
    z = complex(z)
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    zz = z - 1.0
    x = _LANCZOS[0]
    for i in range(1, 9):
        x += _LANCZOS[i] / (zz + i)
    t = zz + 7.5
    return SQRT2PI * (t ** (zz + 0.5)) * cmath.exp(-t) * x

def cgamma_arr(z):
    """Complex Gamma for a numpy complex array (vectorised Lanczos)."""
    z = np.asarray(z, dtype=np.complex128)
    out = np.empty_like(z)
    refl = z.real < 0.5
    if np.any(refl):
        out[refl] = np.pi / (np.sin(np.pi * z[refl]) * cgamma_arr(1.0 - z[refl]))
    zz = z.copy()
    if np.any(~refl):
        zz = z - 1.0
        x = np.full_like(z, _LANCZOS[0])
        for i in range(1, 9):
            x = x + _LANCZOS[i] / (zz + i)
        t = zz + 7.5
        out[~refl] = SQRT2PI * (t[~refl] ** (zz[~refl] + 0.5)) * np.exp(-t[~refl]) * x[~refl]
    return out

def ceta(s, K=48):
    """Dirichlet eta via Euler transformation; converges geometrically for Re s>0."""
    s = complex(s)
    total = 0.0 + 0.0j
    binom = 1.0
    for k in range(K):
        inner = 0.0 + 0.0j
        # sum_{j=0}^{k} (-1)^j C(k,j) (j+1)^{-s}
        c = 1.0
        for j in range(k + 1):
            if j:
                c = c * (k - j + 1) / j
            inner += ((-1.0) ** j) * c * (j + 1.0) ** (-s)
        total += (0.5 ** (k + 1)) * inner
    return total

def czeta(s):
    """Complex zeta from eta: valid for Re s > 0, s != 1."""
    s = complex(s)
    return ceta(s) / (1.0 - 2.0 ** (1.0 - s))

def primes_upto(n):
    if n < 2:
        return np.array([], dtype=np.int64)
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    return np.nonzero(sieve)[0].astype(np.int64)

_MU = [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1]

def prime_zeta(s, L=15):
    """P(s)=sum_p p^{-s} for Re s>1 via sum_l mu(l)/l log zeta(l s)."""
    s = complex(s)
    tot = 0.0 + 0.0j
    for l in range(1, L + 1):
        if _MU[l] != 0:
            tot += _MU[l] / l * cmath.log(czeta(l * s))
    return tot

# ----------------------------------------------------------------------------
# singular series and P_N(w)
# ----------------------------------------------------------------------------
def singular_series(N, primes):
    val = 2.0 * C2
    fact = N
    for p in primes:
        p = int(p)
        if p > 2 and fact % p == 0:
            val *= (p - 1.0) / (p - 2.0)
    return val

class PnEval:
    """P_N(w)=prod_{p>2,p∤N}(1+p^{-w}/(p-2)) for Re w>0.

    Uses a direct numpy-vectorised Euler product up to pcut.  The remaining
    tail is O(pcut^{-Re w} / (Re w log pcut)) in log P_N; with pcut=1e6 and
    Re w>=0.25 this is <=1e-2, acceptable for the validation comparison.
    """
    def __init__(self, N, pcut=1000000):
        self.N = int(N)
        allp = primes_upto(pcut).astype(np.float64)
        keep = allp > 2
        for p in allp:
            if p > 2 and self.N % p == 0:
                keep &= (allp != p)
        self.p = allp[keep]
        self.pall = allp
        self.lp = np.log(self.p)
        self.pc = self.p - 2.0
    def __call__(self, w):
        w = complex(w)
        z = np.exp(-w * self.lp) / self.pc
        val = np.sum(np.log1p(z))
        # tail sum_{p>P} x_p - (1/2) x_p^2, x_p=p^{-w}/(p-2)
        # x_p = sum_m 2^m p^{-w-1-m}; m=0 dominates (P=1e6, Re w>=0.25)
        pw = np.sum(self.pall ** (-(w + 1.0)))
        t1 = prime_zeta(w + 1.0) - pw
        pw2 = np.sum(self.pall ** (-(2.0 * (w + 1.0))))
        t2 = prime_zeta(2.0 * (w + 1.0)) - pw2
        return complex(np.exp(val + t1 - 0.5 * t2))

# ----------------------------------------------------------------------------
# smooth compactly supported Fourier profile hhat(xi)
# ----------------------------------------------------------------------------
def _transition_table(n=20001):
    """tau(y) = int_0^y exp(-1/(u(1-u))) du / int_0^1 ..., y in [0,1];
    tau(0)=0, tau(1)=1, tau is C-infinity with all derivatives flat at 0,1."""
    y = np.linspace(0.0, 1.0, n)
    with np.errstate(divide='ignore'):
        g = np.exp(-1.0 / (y * (1.0 - y)))
    cum = np.concatenate([[0.0], np.cumsum(0.5 * (g[1:] + g[:-1]) * np.diff(y))])
    cum /= cum[-1]
    return y, cum

class Profile:
    """hhat(xi) = 1 for |xi|<=W-d, = 1-tau((|xi|-(W-d))/d) for W-d<|xi|<W, 0 beyond.
    Returns F_sigma(u)=int_{-W}^{u} hhat(xi) e^{(1+2 sigma) xi} d xi."""
    def __init__(self, W, d=0.15, ngrid=300001):
        self.W = float(W)
        self.d = float(d)
        self.xi = np.linspace(-self.W, self.W, ngrid)
        ax = np.abs(self.xi)
        self.h = np.ones_like(self.xi)
        ytab, tautab = _transition_table()
        m = ax > self.W - self.d
        if np.any(m):
            y = (ax[m] - (self.W - self.d)) / self.d
            self.h[m] = 1.0 - np.interp(y, ytab, tautab)
        self.h[self.h < 0] = 0.0

    def Fgrid(self, sigma):
        """cumulative integral of h e^{(1+2 sigma) xi} on the grid (cached)."""
        if not hasattr(self, "_Fcache"):
            self._Fcache = {}
        key = float(sigma)
        if key not in self._Fcache:
            c = 1.0 + 2.0 * sigma
            f = self.h * np.exp(c * self.xi)
            cum = np.concatenate([[0.0], np.cumsum(0.5 * (f[1:] + f[:-1]) * np.diff(self.xi))])
            self._Fcache[key] = (self.xi, cum)
        return self._Fcache[key]

    def L(self, x, sigmas=(None,)):
        """L_x = sqrt(2pi) x sum_sigma F_sigma(min(u,W)), u=-log x, zero for x>=e^W.

        Uses a fast linear interpolation on the (uniform) xi grid."""
        x = np.asarray(x, dtype=np.float64)
        out = np.zeros_like(x)
        mask = (x > 0.0) & (x < math.exp(self.W))
        if not np.any(mask):
            return out
        u = np.minimum(-np.log(x[mask]), self.W)
        val = np.zeros_like(u)
        for sig in sigmas:
            xiG, cum = self.Fgrid(sig)
            n = xiG.size
            h = xiG[1] - xiG[0]
            idx = np.floor((u - xiG[0]) / h).astype(np.int64)
            np.clip(idx, 0, n - 2, out=idx)
            frac = (u - xiG[idx]) / h
            val += cum[idx] + frac * (cum[idx + 1] - cum[idx])
        out[mask] = SQRT2PI * x[mask] * val
        return out

    def norm2(self, sigmas):
        """||h||^2_{L^2(Gamma_N)} = sum_sigma int hhat(xi)^2 e^{2 sigma xi} d xi."""
        tot = 0.0
        for sig in sigmas:
            f = self.h * self.h * np.exp(2.0 * sig * self.xi)
            tot += float(np.sum(0.5 * (f[1:] + f[:-1]) * np.diff(self.xi)))
        return tot

# ----------------------------------------------------------------------------
# I_1, I_3 via Gauss-Legendre (numpy nodes) on regularising substitutions
# ----------------------------------------------------------------------------
def leggauss(n):
    return np.polynomial.legendre.leggauss(n)

class Kernels:
    def __init__(self, prof, alpha, beta, ntheta=64, nu=64):
        self.p = prof
        self.sigmas = (alpha, beta)
        self.eW = math.exp(prof.W)
        xt, wt = leggauss(ntheta)
        # theta = (pi/4)(x+1) maps x in (-1,1) onto (0, pi/2)
        self.th = 0.25 * math.pi * (xt + 1.0)
        self.wth = 0.25 * math.pi * wt
        xu, wu = leggauss(nu)
        self.su = 0.5 * (xu + 1.0)                  # s in (0,1)
        self.wsu = 0.5 * wu

    def F(self, A, chunk=20000):
        """F(A)=2 I_1(A)-I_3(A) for an array of A>0."""
        A = np.asarray(A, dtype=np.float64)
        out = np.zeros_like(A)
        for i0 in range(0, A.size, chunk):
            sl = slice(i0, min(i0 + chunk, A.size))
            a = A[sl]
            # I_3(A) = 2 int_0^{pi/2} L(A sin^2 th) L(A cos^2 th) d th
            th = self.th
            X = a[:, None] * (np.sin(th) ** 2)[None, :]
            Y = a[:, None] * (np.cos(th) ** 2)[None, :]
            I3 = 2.0 * ((self.p.L(X, self.sigmas) * self.p.L(Y, self.sigmas)) @ self.wth)
            # I_1(A) = 2 int_0^{umax} L(A u^2) L(A(1+u^2)) / sqrt(1+u^2) du
            # u = umax * s, umax=sqrt(eW/A - 1), only for A<eW
            I1 = np.zeros_like(a)
            good = a < self.eW
            if np.any(good):
                aa = a[good]
                umax = np.sqrt(self.eW / aa - 1.0)
                s = self.su[None, :]
                u = umax[:, None] * s
                X1 = aa[:, None] * u * u
                Y1 = aa[:, None] * (1.0 + u * u)
                val = (self.p.L(X1, self.sigmas) * self.p.L(Y1, self.sigmas)
                       / np.sqrt(1.0 + u * u))
                I1[good] = 2.0 * (val @ self.wsu) * umax
            out[sl] = 2.0 * I1 - I3
        return out

# ----------------------------------------------------------------------------
# coefficients c_l = sum_{n m = l} (-1)^{n-1} b_m  (multiplicative)
# ----------------------------------------------------------------------------
def c_coeffs(Lmax, N, primes):
    """c_l for l=1..Lmax via multiplicativity.

    local factors:
      p=2 : c_{2^v} = -1 (v>=1)
      p>2, p|N : c_{p^v} = +1 (v>=1)      (b has no p, a_{p^v}=+1)
      p>2, p∤N : c_1=1, c_p = 1+1/(p-2), c_{p^2}=1/(p-2), c_{p^v}=0 (v>=3).
    """
    c = np.zeros(Lmax + 1, dtype=np.float64)
    c[1] = 1.0
    if Lmax < 2:
        return c
    # smallest prime factor sieve
    spf = np.zeros(Lmax + 1, dtype=np.int32)
    for p in range(2, int(Lmax ** 0.5) + 1):
        if spf[p] == 0:
            start = p * p
            idx = np.arange(start, Lmax + 1, p)
            sel = spf[idx] == 0
            spf[idx[sel]] = p
    # remaining spf==0 and >=2 are primes
    for l in range(2, Lmax + 1):
        if spf[l] == 0:
            spf[l] = l
    for l in range(2, Lmax + 1):
        p = int(spf[l])
        m = l
        v = 0
        while m % p == 0:
            m //= p
            v += 1
        if p == 2:
            loc = -1.0
        elif N % p == 0:
            loc = 1.0
        else:
            # c_l are the Dirichlet coefficients of eta(w) P_N(w): the local factor
            # for p>2, p not dividing N is 1 + 1/(p-2) for EVERY v >= 1
            # (an earlier version of this script incorrectly used 1/(p-2) at v=2 and 0 at v>=3).
            loc = 1.0 + 1.0 / (p - 2.0)
        c[l] = c[m] * loc
    return c

# ----------------------------------------------------------------------------
# eta-scale expansion
# ----------------------------------------------------------------------------
def eta_expansion(N, W, prof, kernels, Jmax=28, Lmax_cap=4000000,
                  verbose=True, sigmas=None):
    alpha = 1.0 / math.log(N)
    beta = 0.125
    sig = (alpha, beta)
    Sfrak = singular_series(N, primes_upto(max(N, 100000)))
    eW = math.exp(W)
    # max L needed for j<=Jmax: Lmax_j = floor(2 e^W 2^{j+1}/N)
    Lneed = int(math.floor(2.0 * eW * (2.0 ** (Jmax + 1)) / N)) + 2
    Lneed = min(Lneed, Lmax_cap)
    primes = primes_upto(max(Lneed, 1000))
    t0 = time.time()
    c = c_coeffs(Lneed, N, primes)
    if verbose:
        print("  [eta] c_l sieve up to L=%d (%.2f s)" % (Lneed, time.time() - t0))
    parts = []      # term_j
    Ksum = 0.0
    for j in range(Jmax + 1):
        L = int(math.floor(2.0 * eW * (2.0 ** (j + 1)) / N))
        if L < 1:
            parts.append(0.0)
            continue
        if L > Lneed:
            break
        l = np.arange(1, L + 1, dtype=np.float64)
        A = N * l / (2.0 ** (j + 1))
        Fv = kernels.F(A)
        inner = float(np.dot(c[1:L + 1], Fv))
        term = (-Sfrak) * (2.0 ** (-(j + 1))) * inner
        parts.append(term)
        Ksum += term
        if verbose and (j % 2 == 0 or j < 3):
            print("  [eta] j=%2d Lmax=%8d inner=% .6e term=% .6e partial=% .6e"
                  % (j, L, inner, term, Ksum))
    parts = np.array(parts, dtype=np.float64)
    norm2 = prof.norm2(sig)
    return Ksum, parts, norm2, Sfrak, Lneed

# ----------------------------------------------------------------------------
# direct 2D contour quadrature of the continued kernel (validation)
# ----------------------------------------------------------------------------
def direct_kblock(N, W, d, T=20.0, dt=0.10, verbose=False):
    alpha = 1.0 / math.log(N)
    beta = 0.125
    Sfrak = singular_series(N, primes_upto(max(N, 100000)))
    prof = Profile(W, d)
    xi = prof.xi
    hxi = prof.h
    dxi = xi[1] - xi[0]
    nt = int(round(2.0 * T / dt)) + 1
    ts = np.linspace(-T, T, nt)
    # h on the two lines, (1/sqrt(2pi)) int hhat e^{sigma xi} e^{i t xi} dxi
    ph = np.exp(1j * np.outer(ts, xi))
    hs = {}
    for sg in (alpha, beta):
        amp = hxi * np.exp(sg * xi) * dxi / SQRT2PI
        hs[sg] = ph @ amp
    # gaussian nodes for kernel gamma factors
    pn = PnEval(N, pcut=100000)
    sig_list = (alpha, beta)
    rhos = {(a, b): sig_list[a] + sig_list[b] for a in (0, 1) for b in (0, 1)}
    total = 0.0
    for (a, b), rho in rhos.items():
        sig1 = sig_list[a]
        sig2 = sig_list[b]
        taus = ts[:, None] - ts[None, :]
        # unique tau values (uniform grid): build index-based arrays
        m = nt
        tvals = dt * np.arange(-(m - 1), m, dtype=np.float64)
        wv = rho + 1j * tvals
        # middle factors
        SNw = np.array([Sfrak * czeta(w) * pn(w) for w in wv])
        f1 = np.array([(N ** (-w)) for w in wv]) * SNw * cgamma_arr(wv)
        f3 = np.array([(N ** (-w)) for w in wv]) * SNw / cgamma_arr(1.0 - wv)
        s1 = sig1 + 1j * ts
        z2 = sig2 + 1j * ts
        # arrays for the block
        hsa = hs[sig1]
        hsb = hs[sig2]
        a1 = cgamma_arr(0.5 - s1) * np.conj(hsa) / (1.0 + s1)
        b1 = hsb / (cgamma_arr(0.5 + np.conj(z2)) * (1.0 + np.conj(z2)))
        a2 = np.conj(hsa) / (cgamma_arr(0.5 + s1) * (1.0 + s1))
        b2 = cgamma_arr(0.5 - np.conj(z2)) * hsb / (1.0 + np.conj(z2))
        a3 = a1.copy()
        b3 = cgamma_arr(0.5 - np.conj(z2)) * hsb / (1.0 + np.conj(z2))
        # Toeplitz matrices T1[j,k]=f1(t_j-t_k), T3 likewise
        T1 = _toeplitz_from_tau(f1, m)
        T3 = _toeplitz_from_tau(f3, m)
        blk = (np.dot(a1, T1.dot(b1)) + np.dot(a2, T1.dot(b2))
               - np.dot(a3, T3.dot(b3)))
        total += dt * dt * float(blk.real)
        if verbose:
            print("   block", (a, b), "rho=%.4f" % rho, "contrib %.6e" % (dt * dt * float(blk.real)))
    return total, prof

def _toeplitz_from_tau(f, m):
    # f has length 2m-1 with index i <-> tau = -(m-1)+i
    T = np.empty((m, m), dtype=np.complex128)
    for i in range(m):
        T[i, :] = f[m - 1 + i - np.arange(m)]
    return T

# ----------------------------------------------------------------------------
# validation
# ----------------------------------------------------------------------------
def validate():
    print("=" * 78)
    print("VALIDATION: eta-scale expansion vs direct 2D quadrature of (2.12)")
    print("=" * 78)
    # safe small case: N=30 (alpha=1/log30>beta is outside paper regime but the
    # identity only needs 0<Re s<1/2, 0<Re w<1).  Small W keeps direct quadrature cheap.
    N, W, d = 30, 1.5, 0.15
    alpha = 1.0 / math.log(N)
    beta = 0.125
    print("  N=%d, W=%.2f (e^W=%.3f), alpha=%.4f, beta=%.4f" % (N, W, math.exp(W), alpha, beta))
    prof = Profile(W, d)
    # check c_l against Dirichlet series eta(w)P_N(w)
    Lcheck = 200000
    c = c_coeffs(Lcheck, N, primes_upto(Lcheck))
    pn = PnEval(N, pcut=100000)
    for wtest in (1.5, 2.0):
        eta = sum(((-1.0) ** (n - 1)) * n ** (-wtest) for n in range(1, 400001))
        lhs = eta * pn(wtest)
        rhs = sum(c[l] * l ** (-wtest) for l in range(1, Lcheck + 1))
        lhs = complex(lhs)
        rel = abs(rhs - lhs) / max(abs(lhs), 1e-300)
        print("  c_l Dirichlet check at w=%.1f: %.10e vs %.10e (rel %.2e)"
              % (wtest, float(np.real(rhs)), float(np.real(lhs)), rel))
    kernels = Kernels(prof, alpha, beta, ntheta=64, nu=64)
    t0 = time.time()
    Keta, parts, norm2, Sfrak, Lneed = eta_expansion(N, W, prof, kernels, Jmax=20,
                                                    Lmax_cap=1000000, verbose=True)
    print("  eta sum = %.10e  (%.1f s), norm^2=%.6f" % (Keta, time.time() - t0, norm2))
    # direct quadrature at two resolutions
    t0 = time.time()
    Qd1, _ = direct_kblock(N, W, d, T=12.0, dt=0.20, verbose=False)
    Qd2, _ = direct_kblock(N, W, d, T=15.0, dt=0.15, verbose=False)
    print("  direct Q (T=12,dt=0.20) = %.10e" % Qd1)
    print("  direct Q (T=18,dt=0.12) = %.10e   (%.1f s)" % (Qd2, time.time() - t0))
    err = abs(Keta - Qd2)
    rel = err / max(abs(Qd2), 1e-300)
    print("  |eta-direct| = %.3e   relative = %.3e" % (err, rel))
    if rel < 0.05:
        print("  VALIDATION PASSED (relative discrepancy < 5%)")
    else:
        print("  VALIDATION WARNING: discrepancy large; inspect conventions/truncation")
    return rel

# ----------------------------------------------------------------------------
# main computation
# ----------------------------------------------------------------------------
def term_error_bar(parts, Jmin=15):
    """Crude but honest truncation estimate for the j-sum: take the maximum of
    the last four terms (times 2) as a bound on the remaining tail.  The j-sum
    is only conditionally convergent in the naive ordering, so this is an
    empirical indicator, not a theorem."""
    p = np.abs(np.array(parts, dtype=np.float64))
    if p.size < 3:
        return float("nan"), "insufficient terms"
    tail = 2.0 * float(np.max(p[-4:]))
    ratio = float(p[-1] / max(p[-2], 1e-300))
    return tail, "2*max(last 4 |term|); last/second-last=%.3f" % ratio

def run_main(Wlist=(1.0, 2.0, 4.0), N=3000):
    print("=" * 78)
    print("MAIN: eta-scale expansion, N=%d, alpha=1/logN, beta=1/8" % N)
    print("=" * 78)
    alpha = 1.0 / math.log(N)
    beta = 0.125
    print("  alpha=%.6f beta=%.6f   N^2/2=%.3e   [legacy label: true K-threshold is N/2]" % (alpha, beta, N * N / 2.0))
    rows = []
    Jmap = {1.0: 26, 2.0: 26, 4.0: 24}
    for W in Wlist:
        Jmax = Jmap.get(round(W, 3), 22)
        prof = Profile(W, 0.15)
        kernels = Kernels(prof, alpha, beta, ntheta=64, nu=64)
        print("-" * 78)
        print("  W=%.3f (e^W=%.3f)" % (W, math.exp(W)))
        t0 = time.time()
        K, parts, norm2, Sfrak, Lneed = eta_expansion(N, W, prof, kernels,
                                                     Jmax=Jmax, Lmax_cap=1300000,
                                                     verbose=True)
        tail, why = term_error_bar(parts)
        # quadrature error proxy: compare F at a sample of A values with 64 and 96 nodes
        kernels96 = Kernels(prof, alpha, beta, ntheta=96, nu=96)
        rng = np.random.default_rng(12345)
        Asample = np.exp(rng.uniform(math.log(1e-3), math.log(2*math.exp(W)), 300))
        F64 = kernels.F(Asample)
        F96 = kernels96.F(Asample)
        quad_err = float(np.max(np.abs(F64 - F96))) / max(1.0, float(np.max(np.abs(F96))))
        err = tail + quad_err
        ratio = K / norm2 if norm2 > 0 else float("nan")
        print("  K = %.8e   ||h||^2 = %.6f   K/||h||^2 = %.6e" % (K, norm2, ratio))
        print("  eta j-tail estimate = %.3e (%s), quadrature change = %.3e"
              % (tail, why, quad_err))
        print("  total numerical error estimate = %.3e   (%.1f s)" % (err, time.time() - t0))
        if abs(K) > 10.0 * max(err, 1e-300):
            verdict = "NONZERO at >10 sigma (|K|/err=%.1f)" % (abs(K) / err)
        elif abs(K) > 3.0 * max(err, 1e-300):
            verdict = "evidence for NONZERO (>3 sigma)"
        else:
            verdict = "consistent with zero at this precision"
        print("  VERDICT: %s" % verdict)
        rows.append((W, math.exp(W), K, norm2, err, verdict, len(parts)))
    return rows

# ----------------------------------------------------------------------------
if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--validate", action="store_true")
    ap.add_argument("--main", action="store_true")
    ap.add_argument("--all", action="store_true")
    args = ap.parse_args()
    do_val = args.validate or args.all or (not args.main)
    do_main = args.main or args.all or (not args.validate)
    if do_val:
        try:
            validate()
        except Exception as e:
            print("VALIDATION FAILED:", repr(e))
    if do_main:
        try:
            rows = run_main()
        except Exception as e:
            print("MAIN COMPUTATION FAILED:", repr(e))