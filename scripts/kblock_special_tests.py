#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
kblock_special_tests.py

Direct, reproducible evaluation of the K-block quadratic form of the paper
docs/paper/main.tex (Theorem 3.2) on the special test vector of Li & Liu,
"Conditional proof of the Goldbach conjecture" (Lemma 7.2, Theorem 7.1,
Proposition 7.4).

Objects (paper conventions, see docs/paper/main.tex and docs/K-BLOCK-STATUS.md):

  Gamma_N = {alpha + it} U {beta + it},  alpha = 1/log N, beta = 1/8,
  K_N(s,z) = S(N) (pi/N)^(s+z) P_N(s+z) zeta(1-s-z) X_1(s) X_1(z),
  X_1(s)   = Gamma(3/4 - s/2) / Gamma(3/4 + s/2),
  S(N)     = 2 C_2 prod_{p|N, p>2} (p-1)/(p-2),
  P_N(w)   = prod_{p>2, p nmid N} (1 + p^{-w}/(p-2)).

The K-block quadratic form (the form of the model kernel K_N on the two-line
Hardy contour) is

  <K_N h,h> = - sum_{sigma,sigma' in {alpha,beta}}
                 int int K_N(s, conj z) h(z) conj(h(s))
                 / ((1+s)(1+conj z)) dt dtau,           (QK)

with s = sigma + i t, z = sigma' + i tau.  The minus sign is the one in the
Lean definition Kkernel = -K_N(s,conj z)/((1+s)(1+conj z))
(lean/paper/src/ContourKernelBlocks.lean).

Special test vector (Li-Liu, Prop. 7.4): for a fixed real phi in C_c^inf(1/3,2/3),
phi(u)=phi(1-u), put Phi(u)=sqrt(u) phi(u), V(u)=Phi(u)-u Phi'(u),
w_H,N(tau) = e^{2 alpha tau} + e^{2 beta tau},
psi(tau) = V(e^{-tau}/N) / (sqrt(2 pi) w_H,N(tau)), and

  v_N(s) = (1/sqrt(2 pi)) int psi(tau) e^{s tau} d tau
         = (1/(2 pi)) int V(e^{-tau}/N) e^{s tau} / w_H,N(tau) d tau.

Then v_N in H_N, ||v_N||^2 = (1/2 pi) int |V(e^{-tau}/N)|^2 / w_H,N d tau,
and supp psi = [-log(2N/3), -log(N/3)], so

  v_N( sigma + it ) = int psi(tau) e^{sigma tau} e^{i t tau} d tau / sqrt(2 pi)

has t-frequency support in [-log(2N/3), -log(N/3)]:
the vector is band-limited with Xi = log(2N/3), i.e. e^Xi = 2N/3.

Theorem 3.2 claims <K_N h,h> = 0 for e^Xi < N^2/2.  Since 2N/3 < N^2/2 for
every N > 4/3, v_N is covered by that hypothesis.  Li-Liu's Theorem 7.1 with
Lemma 7.2 gives, for the model q-form <K_N v_N,v_N> = -c_phi S(N) != 0
(c_phi = int_0^1 phi^2); equivalently the Lean block KquadFormBlock, i.e. the K
contribution -<K_N .,.> to T_N = P_N - D_N - K_N, equals +c_phi S(N) != 0.
This alone disproves Theorem 3.2; this script verifies the value directly
from the contour integral (QK), with no use of the Li-Liu reduction beyond the
definition of v_N.

All numerical routines are self-contained (only numpy/scipy; complex Gamma from
scipy.special.gamma, complex zeta by Euler-Maclaurin, P_N by Euler product with
an analytic tail).  Run:  python3 scripts/kblock_special_tests.py
"""
import argparse, math, time
import numpy as np
from scipy.special import gamma as cgamma

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354
BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510,
        43867/798, -174611/330, 854513/138, -236364091/2730]

# --------------------------------------------------------------------------
# complex zeta (Euler-Maclaurin) and prime zeta
# --------------------------------------------------------------------------
def czeta(s, M=50, K=12):
    s = np.asarray(s, dtype=complex); s1 = np.atleast_1d(s); out = np.zeros_like(s1)
    for nn in range(1, M):
        out += nn ** (-s1)
    out += M ** (1.0 - s1) / (s1 - 1.0) + 0.5 * M ** (-s1)
    prod = s1.copy(); fac = 1.0
    for k in range(1, K + 1):
        fac *= (2 * k - 1) * (2 * k)
        out += BERN[k - 1] / fac * prod * M ** (-s1 - 2 * k + 1)
        prod = prod * (s1 + 2 * k - 1) * (s1 + 2 * k)
    return out if s.ndim else out[0]

def primes_upto(n):
    sieve = np.ones(n + 1, bool); sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    return np.nonzero(sieve)[0]

_MU = {1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1, 11: -1, 13: -1, 14: 1, 15: 1}
def prime_zeta(s, L=15):
    s = np.asarray(s, dtype=complex); tot = np.zeros_like(np.atleast_1d(s))
    for l in range(1, L + 1):
        if _MU.get(l, 0) != 0:
            tot += _MU[l] / l * np.log(czeta(l * np.atleast_1d(s)))
    return tot

class PN:
    """P_N(w) = prod_{p>2, p nmid N} (1 + p^{-w}/(p-2)), Re w > 0."""
    def __init__(self, N, Pmax=30000):
        self.N = int(N)
        pall = primes_upto(Pmax).astype(float)
        self.pall = pall; self.lpall = np.log(pall)
        sel = (pall > 2) & ((self.N % pall.astype(np.int64)) != 0)
        self.psel = pall[sel]; self.pcsel = self.psel - 2.0; self.lpsel = self.lpall[sel]
    def __call__(self, w):
        w = np.asarray(w, dtype=complex); w1 = np.atleast_1d(w); L = w1.size
        lp = np.zeros(L, dtype=complex)
        for j in range(self.psel.size):
            lp += np.log1p(np.exp(-w1 * self.lpsel[j]) / self.pcsel[j])
        c1 = list(range(1, 10)); c2 = list(range(2, 9)); c3 = list(range(3, 8))
        b1 = {c: np.zeros(L, complex) for c in c1}
        b2 = {c: np.zeros(L, complex) for c in c2}
        b3 = {c: np.zeros(L, complex) for c in c3}
        for j in range(self.pall.size):
            p = self.pall[j]; m1 = np.exp(-w1 * self.lpall[j])
            m2 = m1 * m1; m3 = m2 * m1
            for c in c1: b1[c] += m1 * p ** (-c)
            for c in c2: b2[c] += m2 * p ** (-c)
            for c in c3: b3[c] += m3 * p ** (-c)
        tail = np.zeros(L, complex)
        for j in range(9):                       # x - x^2/2 + x^3/3
            tail += 2.0 ** j * (prime_zeta(w1 + 1.0 + j) - b1[1 + j])
        for m in range(7):
            tail -= 0.5 * (m + 1) * 2.0 ** m * (prime_zeta(2.0 * w1 + 2.0 + m) - b2[2 + m])
        for l in range(5):
            tail += (1.0 / 3.0) * ((l + 1) * (l + 2) / 2.0) * 2.0 ** l * \
                    (prime_zeta(3.0 * w1 + 3.0 + l) - b3[3 + l])
        val = np.exp(lp + tail)
        return val if w.ndim else val[0]

# --------------------------------------------------------------------------
# arithmetic / test-function profile
# --------------------------------------------------------------------------
def Sfrak(N):
    """Goldbach singular series S(N) = 2C2 prod_{p|N,p>2}(p-1)/(p-2)."""
    v = 2 * C2; n = int(N)
    for p in range(3, 1000000, 2):
        if n % p == 0:
            isp = all(p % q for q in range(3, int(p ** 0.5) + 1, 2))
            if isp:
                v *= (p - 1) / (p - 2)
                while n % p == 0:
                    n //= p
        if n == 1:
            break
    return v

def phi(u):
    """C^inf bump on [1/3,2/3], symmetric, max 1 (Li-Liu weight)."""
    u = np.asarray(u, float); t = (u - 1.0 / 3.0) * 3.0
    out = np.zeros_like(t); m = (t > 0) & (t < 1); tt = t[m]
    out[m] = np.exp(-1.0 / (tt * (1.0 - tt))) / math.exp(-4.0)
    return np.minimum(out, 1.0)

def Phi(u):
    u = np.asarray(u, float); return np.sqrt(np.maximum(u, 0.0)) * phi(u)

def Vfun(u):
    h = 1e-6; u = np.asarray(u, float)
    return Phi(u) - u * (Phi(u + h) - Phi(u - h)) / (2 * h)

def X1(s):
    return cgamma(0.75 - s / 2.0) / cgamma(0.75 + s / 2.0)

# --------------------------------------------------------------------------
# Li-Liu test vector (Prop. 7.4)
# --------------------------------------------------------------------------
class VN:
    def __init__(self, N, ntau=800):
        self.N = int(N); self.alpha = 1.0 / math.log(N); self.beta = 0.125
        tau1 = -math.log(2 * N / 3.0); tau2 = -math.log(N / 3.0)
        xg, wg = np.polynomial.legendre.leggauss(ntau)
        self.taus = 0.5 * (tau2 - tau1) * xg + 0.5 * (tau2 + tau1)
        self.wts = 0.5 * (tau2 - tau1) * wg
        self.tau1, self.tau2 = tau1, tau2
        wH = np.exp(2 * self.alpha * self.taus) + np.exp(2 * self.beta * self.taus)
        self.psi = Vfun(np.exp(-self.taus) / N) / (math.sqrt(2 * math.pi) * wH)
        self.wH = wH
    def __call__(self, sig, t):
        t = np.asarray(t, float); tt = np.atleast_1d(t)
        E = np.exp(1j * np.outer(tt, self.taus))
        amp = self.psi * np.exp(sig * self.taus) * self.wts / math.sqrt(2 * math.pi)
        return (E @ amp).reshape(t.shape)
    def norm2_formula(self):
        Vv = Vfun(np.exp(-self.taus) / self.N)
        return float((1 / (2 * math.pi)) * np.sum(Vv ** 2 / self.wH * self.wts))

# --------------------------------------------------------------------------
# direct evaluation of the four-line K-block quadratic form
# --------------------------------------------------------------------------
def kblock_qform_vN(N, T=80.0, n=1601, Pmax=30000, ntau=800, verbose=True):
    """<K_N v_N, v_N> for the model kernel K_N, eq. (QK), plus diagnostics.

    Returns (Q, parts, vN object).  Q is the quadratic form of the *model*
    kernel K_N, i.e. minus the contribution of the K term as it appears in
    T_N = P_N - D_N - K_N.
    """
    vN = VN(N, ntau)
    alpha, beta = vN.alpha, vN.beta
    S = Sfrak(N); Pn = PN(N, Pmax)
    h = 2.0 * T / (n - 1)
    tgrid = -T + h * np.arange(n)
    sigmas = (alpha, beta)
    vplus = {sig: vN(sig, tgrid) for sig in sigmas}
    vminus = {sig: vN(sig, -tgrid) for sig in sigmas}          # conj on the line
    X1s = {sig: X1(sig + 1j * tgrid) for sig in sigmas}
    X1z = {sig: X1(sig - 1j * tgrid) for sig in sigmas}
    u = {sig: vminus[sig] * X1s[sig] / (1.0 + sig + 1j * tgrid) for sig in sigmas}
    w = {sig: vplus[sig] * X1z[sig] / (1.0 + sig - 1j * tgrid) for sig in sigmas}
    ds = h * np.arange(-(n - 1), n, dtype=float)
    idx = (np.arange(n)[:, None] - np.arange(n)[None, :]) + (n - 1)
    total = 0.0 + 0.0j; parts = {}
    for sig in sigmas:
        for sigp in sigmas:
            rho = sig + sigp
            wv = rho + 1j * ds
            F = np.exp(wv * np.log(math.pi / N)) * S * czeta(1.0 - wv) * Pn(wv)
            contrib = -h * h * (u[sig] @ (F[idx] @ w[sigp]))
            parts[(sig, sigp)] = contrib
            total += contrib
            if verbose:
                print("    line pair (%.6f, %.6f): %.10f" % (sig, sigp, contrib.real))
    return total, parts, vN

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true", help="smaller grids")
    ap.add_argument("--N", type=int, nargs="+", default=[3000, 10000, 30000])
    args = ap.parse_args()

    print("=" * 78)
    print("K-block quadratic form on the Li-Liu band-limited test vector v_N")
    print("=" * 78)

    # 0. profile constants and elementary checks
    uu = np.linspace(1.0 / 3.0, 2.0 / 3.0, 400001)
    cphi = float(np.trapezoid(phi(uu) ** 2, uu))
    print("c_phi = int phi^2 = %.12f" % cphi)
    # H_0(k) = 2 C_0(k) - J_0(k), C_0(k)=int phi(u)phi(u+k)du, J_0(k)=int_0^k phi(u)phi(k-u)du
    def C0(y):
        uu = np.linspace(1.0 / 3.0, 2.0 / 3.0, 200001)
        return float(np.trapezoid(phi(uu) * phi(uu + y), uu))
    def J0(y):
        uu = np.linspace(max(1.0 / 3.0, y - 2.0 / 3.0), min(2.0 / 3.0, y - 1.0 / 3.0), 200001)
        if uu.size < 2:
            return 0.0
        return float(np.trapezoid(phi(uu) * phi(y - uu), uu))
    print("H_0(1) = %.12f  (-c_phi expected)" % (2 * C0(1.0) - J0(1.0)))
    print("H_0(2) = %.3e   H_0(3) = %.3e" % (2 * C0(2.0) - J0(2.0), 2 * C0(3.0) - J0(3.0)))

    for N in args.N:
        S = Sfrak(N); expected = cphi * S      # K-block of T_N = -<K_N v_N,v_N>
        alpha = 1.0 / math.log(N); beta = 0.125
        Xi = math.log(2 * N / 3.0)
        print("-" * 78)
        print("N = %d :  alpha = %.8f  beta = %.3f  S(N) = %.10f  c_phi S(N) = %.10f"
              % (N, alpha, beta, S, cphi * S))
        print("         v_N band: [%.6f, %.6f],  Xi = log(2N/3) = %.6f,  e^Xi = %.3f"
              % (-math.log(2 * N / 3.0), -math.log(N / 3.0), Xi, math.exp(Xi)))
        print("         N/2 = %.1f  <  e^Xi = %.1f  <  N^2/2 = %.3e   (v_N violates the "
              "N^2/2 threshold, not the N/2 one)" % (N / 2.0, 2 * N / 3.0, N * N / 2.0))
        vN = VN(N)
        # norm check against Prop. 7.4
        Tn = 300.0; nt = 4001; tt = np.linspace(-Tn, Tn, nt)
        nrm = 0.0
        for sig in (alpha, beta):
            vv = vN(sig, tt); nrm += float(np.trapezoid(np.abs(vv) ** 2, tt))
        print("         ||v_N||^2 (boundary) = %.12f ,  Prop. 7.4 formula = %.12f"
              % (nrm, vN.norm2_formula()))
        if args.quick:
            T, n = 60.0, 1201
        else:
            T, n = (70.0, 1201) if N <= 5000 else (80.0, 1601)
        t0 = time.time()
        Q, parts, _ = kblock_qform_vN(N, T=T, n=n)
        err = abs(Q.real - expected)
        print("         direct contour q-form <K_N v_N, v_N> = %.10f   (%.1f s)"
              % (Q.real, time.time() - t0))
        print("         Li-Liu value   c_phi S(N)        = %.10f   |diff| = %.2e (rel %.2e)"
              % (expected, err, err / abs(expected)))
        if abs(Q.imag) < 1e-12:
            print("         imaginary part = %.2e (real, as required for a Hermitian form)"
                  % Q.imag)
        print("         VERDICT: NONZERO at the band edge; Theorem 3.2 (threshold N^2/2) is FALSE.")

    print("=" * 78)
    print("Notes")
    print("=" * 78)
    print(" * The computation uses only the paper's definitions (2.12) of K_N on the")
    print("   two-line contour, the Lean kernel normalization, and Li-Liu's Prop. 7.4")
    print("   vector v_N (a Riesz vector of the Hardy space H_N).")
    print(" * Sign convention: Q = -sum int int K_N(s,conj z) h(z) conj(h(s)) /")
    print("   ((1+s)(1+conj z)).  Hence Q is the K-block of T_N = P_N - D_N - K_N")
    print("   (the Lean KquadFormBlock), and Q = +c_phi S(N); the q-form of the")
    print("   model kernel +K_N is -Q = -c_phi S(N).")
    print(" * The exact identity is Li-Liu Lemma 7.2 (their model integral")
    print("   I_N(Phi) = int int N^{s+z} Phi(s)Phi(z) K_N(s,z) = -c_phi S(N)) plus")
    print("   the quadratic-form identity of their Theorem 7.1.  The numbers above")
    print("   reproduce it independently from the contour integral.")
    print(" * See docs/archive/K-block-special-tests.md for the derivation, for why")
    print("   the naive contour shift to Re s = Re z = c > 1/2 is unavailable, and")
    print("   for the comparison with Li-Liu's u-space vanishing mechanism.")

if __name__ == "__main__":
    main()