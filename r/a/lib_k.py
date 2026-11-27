"""r/a/lib_k.py -- explicit model kernel K_N and its quadratic forms.

Discipline:
  * paper convention g_194 = g_prim + e_chi is NOT needed here (K_N has no characters);
    it is used only in the collapse verification via audit/b/audit_lib.py.
  * NO Dirichlet series for L'/L (we never use L'/L here).
  * P_N(w) computed from its Euler product (never ll_kernel.batch_PN / num_core.logPN_batch).
"""
import sys, os, math
import numpy as np
from scipy.special import gamma as Gamma, exp1

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import ll_core as LC

LOG2 = math.log(2.0)
_C2 = 0.660161815846869573927812110014555778432623

# ------------------------------------------------------------------ primes
_PRIMES_CACHE = {}
def primes_upto(n):
    n = int(n)
    if n not in _PRIMES_CACHE:
        s = np.ones(n + 1, bool); s[:2] = False
        for i in range(2, int(n ** 0.5) + 1):
            if s[i]:
                s[i * i::i] = False
        _PRIMES_CACHE[n] = np.nonzero(s)[0].astype(np.int64)
    return _PRIMES_CACHE[n]

_PS = None
def _prime_data(X):
    global _PS
    if _PS is None or _PS[0] != X:
        P = primes_upto(X).astype(float)
        _PS = (X, P, np.log(P))
    return _PS[1], _PS[2]


def _N_primes(N):
    """primes dividing N (with p>2 relevant, but return all)."""
    out = []
    n = int(N)
    for p in primes_upto(int(math.isqrt(n)) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            out.append(int(p))
    if n > 1:
        out.append(int(n))
    return out


def S_ser(N):
    return LC.S_ser(N)


def log_PN(w, N, X=20000):
    """log P_N(w) = sum_{p>2, p nmid N} log(1 + p^{-w}/(p-2)),  Re w > 0.

    Euler product over p <= X (exact) + analytic tail from the prime density
    1/log t for p > X, expanded in powers of 2/p.
    """
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    P, LP = _prime_data(X)
    P = P[P > 2]
    bad = set(_N_primes(N)) | {2}
    keep = np.array([int(p) not in bad for p in P])
    Pk = P[keep]
    r = np.power(Pk[None, :], -w[:, None])          # (nw, npr)
    main = np.log1p(r / (Pk[None, :] - 2.0)).sum(axis=1)
    # ---- tail: sum_{p>X} [ x - x^2/2 + x^3/3 - ... ],  x = p^{-w}/(p-2)
    # with 1/(p-2)^k = p^{-k} sum_m C(k+m-1,m) (2/p)^m
    tail = np.zeros_like(w)
    u0 = math.log(X)
    for k in range(1, 5):
        acc = np.zeros_like(w)
        for mm in range(0, 7):
            Ck = math.comb(k + mm - 1, mm) * (2.0 ** mm)
            s = k * w + (k + mm)                     # exponent: p^{-s}
            T = exp1((s - 1.0) * u0)                 # ~ sum_{p>X} p^{-s}
            # remove primes p|N (p>2) that were counted in the density tail
            for q in bad:
                if q > X:
                    T = T - q ** (-s)
            acc = acc + Ck * T
        tail += ((-1) ** (k + 1) / k) * acc
    return main + tail


def P_N(w, N, X=20000):
    return np.exp(log_PN(np.atleast_1d(w), N, X))


def zeta_c(w):
    """zeta(w) for a complex array via Euler-Maclaurin (same scheme as ll_core.hurwitz,
    but broadcasting over the s-array)."""
    s = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    Nn, Kk = 64, 20
    tot = np.zeros_like(s)
    for n in range(Nn):
        tot += (1.0 + n) ** (-s)
    ww = float(1 + Nn)
    tot += ww ** (1.0 - s) / (s - 1.0) + 0.5 * ww ** (-s)
    rs = np.ones_like(s)
    for k in range(1, Kk + 1):
        m = 2 * k - 1
        rs = s if k == 1 else rs * (s + (m - 2)) * (s + (m - 1))
        tot += float(LC._B[2 * k]) / math.factorial(2 * k) * rs * ww ** (-s - 2 * k + 1)
    return tot


def X1(u):
    return Gamma(0.75 - u / 2.0) / Gamma(0.75 + u / 2.0)


def ksymbol(rho, lags, N):
    """h_rho(lag) = S(N) exp(rho*L + i*lag*L) P_N(rho+i lag) zeta(1-rho-i lag),
    L = log(pi/N).  This is the Toeplitz symbol of the K_N block with
    Re s + Re z = rho and lag = t - u."""
    L = math.log(math.pi / float(N))
    w = rho + 1j * lags
    SN = S_ser(N)
    return SN * np.exp(w * L) * P_N(w, N) * zeta_c(1.0 - w)


def _sym_cache(sigs, M, dt, N):
    subs = {}
    for sa in sigs:
        for sb in sigs:
            rho = round(sa + sb, 12)
            if rho not in subs:
                subs[rho] = ksymbol(rho, np.arange(-(M - 1), M) * dt, N)
    return subs


def kernel_matrix_block(sig_s, sig_z, ts, us, N, sym=None):
    """K(s,\bar z)/((1+s)(1+\bar z)) for s=sig_s+i t, z=sig_z+i u (dense block)."""
    rho = sig_s + sig_z
    M, L = len(ts), len(us)
    dt = ts[1] - ts[0]
    if sym is None:
        sym = ksymbol(rho, np.arange(-(M - 1), L) * dt, N)
    Ds = X1(sig_s + 1j * ts) / (1.0 + sig_s + 1j * ts)
    Dz = X1(sig_z + 1j * us) / (1.0 + sig_z + 1j * us)
    Hm = sym[(np.arange(M)[:, None] - np.arange(L)[None, :]) + (M - 1)]
    return Ds[:, None] * Hm * np.conj(Dz)[None, :]


def quadK(h_lines, sigs, ts, N):
    """<K h,h> = sum_{c,d} dt^2 sum_ij conj(h_c[i]) K_cd[i,j] h_d[j]; returns complex."""
    dt = ts[1] - ts[0]
    M = len(ts)
    subs = _sym_cache(sigs, M, dt, N)
    Q = 0.0 + 0j
    for a, sa in enumerate(sigs):
        for b, sb in enumerate(sigs):
            Kb = kernel_matrix_block(sa, sb, ts, ts, N, sym=subs[round(sa + sb, 12)])
            Q += dt * dt * np.sum(np.conj(h_lines[a])[:, None] * Kb * h_lines[b][None, :])
    return Q
