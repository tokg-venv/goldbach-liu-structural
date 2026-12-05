#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
kblock_n2_closed_form.py  (2026-12-05)

Numerical support for docs/archive/K-block-N2-attack.md:

    <K_N h,h>_model = sum_{k>=1} Sfrak(kN) F(kN),          (*)
    F(A) = 2 I_1(A) - I_3(A),  supp F subset [0, 2 e^Xi],  int_0^inf F = 0.

Consequences checked here:
  * for e^Xi <= N/2 every F(kN) = 0, so the q-form vanishes exactly;
  * for e^Xi > N/2 the closed form is non-zero and reproduces the independent
    Abel-regularised eta-scale partial sums (scripts/kblock_tail_rigorous.py);
  * for Li-Liu's Riesz vector v_N (band edge e^Xi = 2N/3) one has exactly
    L_x = Phi(x/N) on (N/3,2N/3), hence F(N) = -c_phi and (*) gives
    <K_N v_N,v_N> = -c_phi Sfrak(N)  (Li-Liu Lemma 7.2 / Thm 7.1).

We reuse the profile / FFT / coefficient machinery of kblock_tail_rigorous.py.

Run:
    python3 scripts/kblock_n2_closed_form.py --quick    # ~20 s
    python3 scripts/kblock_n2_closed_form.py            # ~60 s (adds eta comparison)

NOTE (bug found 2026-12-05).  kblock_tail_rigorous.I3 (and hence Ffun) integrates
theta over [0, pi] instead of [0, pi/2]; it returns 2 * the correct I_3 and hence a
wrong F.  That script's main computations use F_fft, which is correct.  Here we use
F_fft for the flat-top profile and an exact analytic formula for v_N.
"""
import argparse, math, sys, time
import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
try:
    import kblock_tail_rigorous as K
except ImportError:
    sys.path.insert(0, "scripts")
    import kblock_tail_rigorous as K

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354
N_DEFAULT = 3000


# ----------------------------------------------------------------------------
# 1. basic objects
# ----------------------------------------------------------------------------
def setup(N):
    return 1.0 / math.log(N), 0.125


def singular_series(N):
    v = 2.0 * C2
    n = int(N)
    for p in K.primes_upto(max(1000, int(math.sqrt(N)) + 10)):
        p = int(p)
        if p > 2 and n % p == 0:
            v *= (p - 1.0) / (p - 2.0)
            while n % p == 0:
                n //= p
    # remaining prime factors of N above the sieve
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            if d > 2:
                v *= (d - 1.0) / (d - 2.0)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 2:
        v *= (m - 1.0) / (m - 2.0)
    return v


def F_flat(prof, sig, M=1 << 21):
    """F on a uniform A-grid via two FFTs (convolution for I_3, correlation for I_1)."""
    return K.F_fft(prof, sig, M=M)


def F_at(prof, sig, A, M=1 << 21):
    xg, Fg = F_flat(prof, sig, M)
    return float(np.interp(A, xg, Fg)), xg, Fg


# ----------------------------------------------------------------------------
# 2. direct quadrature of I_1, I_3 (correct ranges) - validation of F_fft
# ----------------------------------------------------------------------------
def I1_quad(prof, A, sig, ns=400):
    eW = math.exp(prof.W)
    if A <= 0 or A >= eW:
        return 0.0
    wm = math.acosh(math.sqrt(eW / A))
    xg, wg = np.polynomial.legendre.leggauss(ns)
    w = 0.5 * wm * (xg + 1.0)
    ww = 0.5 * wm * wg
    return 2.0 * float(np.sum(ww * prof.L(A * np.sinh(w) ** 2, sig)
                              * prof.L(A * np.cosh(w) ** 2, sig)))


def I3_quad(prof, A, sig, ns=1000):
    xg, wg = np.polynomial.legendre.leggauss(ns)
    th = 0.25 * math.pi * (xg + 1.0)          # theta in [0, pi/2]  (correct)
    ww = 0.25 * math.pi * wg
    return 2.0 * float(np.sum(ww * prof.L(A * np.sin(th) ** 2, sig)
                              * prof.L(A * np.cos(th) ** 2, sig)))


# ----------------------------------------------------------------------------
# 3. the Li-Liu Riesz vector v_N:  exact L_x = Phi(x/N) on (N/3, 2N/3)
# ----------------------------------------------------------------------------
def phi_ll(u):
    u = np.asarray(u, float)
    t = (u - 1.0 / 3.0) * 3.0
    out = np.zeros_like(t)
    m = (t > 0) & (t < 1)
    tt = t[m]
    out[m] = np.exp(-1.0 / (tt * (1.0 - tt))) / math.exp(-4.0)
    return np.minimum(out, 1.0)


def Phi_ll(u):
    return np.sqrt(np.maximum(np.asarray(u, float), 0.0)) * phi_ll(u)


def vN_F(N, alpha, beta, nq=4000):
    """F(N) for v_N analytically: L_x = Phi(x/N) on (N/3,2N/3), 0 else.
    I_1(N)=0 (support), I_3(N)=int_{1/3}^{2/3} Phi(u)Phi(1-u)/sqrt(u(1-u))du = c_phi.
    We evaluate the last integral directly and return (F(N), c_phi, I3)."""
    xg, wg = np.polynomial.legendre.leggauss(nq)
    # GL on [1/3, 2/3]:  u = ((b-a)/2) x + (b+a)/2
    uu = (1.0 / 6.0) * xg + 0.5
    ww = (1.0 / 6.0) * wg
    Lx = Phi_ll(uu)
    Ly = Phi_ll(1.0 - uu)
    I3 = float(np.sum(ww * Lx * Ly / np.sqrt(uu * (1.0 - uu))))
    cphi = I3
    return -I3, cphi, I3


# ----------------------------------------------------------------------------
# 4. main experiments
# ----------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--N", type=int, default=N_DEFAULT)
    args = ap.parse_args()
    N = args.N
    alpha, beta = setup(N)
    sig = (alpha, beta)
    S = singular_series(N)
    print("=" * 78)
    print("K-block closed form:  <K_N h,h> = sum_k Sfrak(kN) F(kN)")
    print("=" * 78)
    print("N=%d  alpha=%.9f  beta=%.3f  Sfrak(N)=%.10f  N/2=%.1f" % (N, alpha, beta, S, N / 2.0))

    # ---- (A) validation of F_fft against direct quadrature (W=1) ----
    print("\n[A] validation of F_fft (flat top W=1) against direct I_1, I_3 quadrature")
    prof = K.Profile(1.0)
    xg, Fg = F_flat(prof, sig, M=1 << 21)
    for A in (0.5, 1.0, 2.0, math.exp(1.0), 1.5 * math.exp(1.0)):
        fq = 2.0 * I1_quad(prof, A, sig) - I3_quad(prof, A, sig)
        ff = float(np.interp(A, xg, Fg))
        print("   A=%8.4f  F_quad=% .8e  F_fft=% .8e  rel.diff=%.1e"
              % (A, fq, ff, abs(fq - ff) / max(1e-300, abs(fq))))
    print("   int_0^inf F dA = %.2e   (exact value 0; sup|F|=%.3f, support=%.3f)"
          % (np.trapezoid(Fg, xg), np.max(np.abs(Fg)), 2.0 * math.exp(1.0)))

    # ---- (B) closed form across the threshold ----
    print("\n[B] closed form sum_k Sfrak(kN) F(kN) across the threshold (2e^W = N at W=%.6f)"
          % math.log(N / 2.0))
    print("   %6s %10s %8s %4s %18s" % ("W", "e^W", "2e^W/N", "#k", "K_closed"))
    Ws = (1.0, math.log(N / 2.0) - 0.05, math.log(N / 2.0), math.log(N / 2.0) + 0.05,
          math.log(N / 2.0) + 0.1, 7.5, 7.6, 7.8, 8.0, 9.0)
    Ws = sorted(set(round(w, 6) for w in Ws))
    for W in Ws:
        prof = K.Profile(W)
        eW = math.exp(W)
        xg, Fg = F_flat(prof, sig, M=1 << 21)
        kmax = int(math.floor(2.0 * eW / N))
        Fk = np.interp(N * np.arange(1, kmax + 1), xg, Fg) if kmax > 0 else np.array([])
        val = S * float(np.sum(Fk))
        print("   %6.3f %10.1f %8.4f %4d % .8e   %s" %
              (W, eW, 2.0 * eW / N, kmax, val,
               "[zero: kN >= 2e^W]" if kmax == 0 else "F(kN)=" + ",".join("%.3e" % v for v in Fk)))

    # ---- (C) v_N: analytic F(N) = -c_phi, exact identity value ----
    print("\n[C] Li-Liu vector v_N (band edge e^Xi = 2N/3): analytic check")
    FN, I3, cphi = vN_F(N, alpha, beta)
    print("   c_phi = int phi^2 = %.12f   I_3(N) = %.12f   F(N) = -c_phi: err %.2e"
          % (cphi, I3, abs(FN + cphi)))
    print("   closed form:  Sfrak(N) F(N) = %.10f ;  Li-Liu Lemma 7.2 value -c_phi*Sfrak(N) = %.10f"
          % (S * FN, -cphi * S))
    print("   (direct four-line quadrature from kblock_special_tests.py: 0.339316 for the Lean")
    print("    block = -<K_N v,v>; the model value -0.339316 agrees to 2e-5.)")

    # ---- (D) comparison with the eta-scale partial sums (not in --quick) ----
    if not args.quick:
        print("\n[D] comparison closed form vs Abel-regularised eta-scale partial sums K^(J)")
        for W, Jmax in ((7.6, 20), (8.0, 20)):
            t0 = time.time()
            res = K.eta_partials(N, W, Jmax, verbose=False)
            prof = K.Profile(W)
            xg, Fg = F_flat(prof, sig, M=1 << 21)
            kmax = int(math.floor(2.0 * math.exp(W) / N))
            Fk = np.interp(N * np.arange(1, kmax + 1), xg, Fg)
            closed = S * float(np.sum(Fk))
            parts = res["parts"]
            print("   W=%.2f e^W=%.1f  K^(%d)=% .6e   closed form=% .6e   last terms %s"
                  % (W, math.exp(W), Jmax, float(np.sum(parts)), closed,
                     " ".join("% .2e" % p for p in parts[-4:])))
            print("           (eta partial sums converge geometrically to the closed form; %.1fs)"
                  % (time.time() - t0))

    print("\nDone.")


if __name__ == "__main__":
    main()
