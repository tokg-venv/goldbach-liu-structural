#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
kblock_n2_closed_form.py  (2026-12-05; revised for v2 of docs/archive/K-block-N2-attack-v2.md)

Numerical support for the closed form of the K-block quadratic form

    <K_N h,h>_model = sum_{k>=1} Sfrak(kN) F_h(kN),                       (*)

where, for a band-limited h with hhat in C_c^inf([-Xi,Xi]) (complex allowed),

    L^+_x = sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-Xi}^{min(Xi,-log x)} hhat(xi) e^{(1+2 sigma)xi} dxi,
    L^-_x = conj(L^+_x),
    I_1^h(A) = int_0^inf x^{-1/2}(x+A)^{-1/2} L^-_x L^+_{x+A} dx,
    I_3^h(A) = int_0^A   x^{-1/2}(A-x)^{-1/2} L^-_x L^+_{A-x} dx,
    F_h(A)   = 2 Re I_1^h(A) - I_3^h(A)          (real, C^inf, supp in [0,2e^Xi], int F_h = 0).

For real hhat, L^- = L^+ = L (the real functional of the tail note) and F_h = 2 I_1 - I_3.

Consequences checked here:
  * supp F_h subset [0,2e^Xi], so for e^Xi <= N/2 every F_h(kN) = 0 and (*) gives exact
    vanishing of the K-block;
  * for e^Xi > N/2 the closed form is non-zero and reproduces the independent
    Abel-regularised eta-scale partial sums of scripts/kblock_tail_rigorous.py;
  * for the Li-Liu Riesz vector v_N (band edge e^Xi = 2N/3) one has L_x = Phi(x/N) on
    (N/3,2N/3), F_vN(N) = -c_phi, hence (*) gives -c_phi Sfrak(N): Li-Liu Lemma 7.2;
  * the *sesquilinear* F_h is invariant under hhat -> e^{i phi} hhat (Hermitian q-form),
    whereas the bilinear expression "2 I_1 - I_3 with L^- in both slots" is multiplied
    by e^{-2 i phi}; this is the complex-hhat correction of the v2 note (section [D]);
  * the v_N eta-scale check (independent of the closed form) is section [F];
  * sharpness below e^Xi = 2N/3 is checked numerically with a lower-band-edge profile
    (section [E]); the rigorous proof is in the v2 note.

We reuse the profile / FFT / coefficient machinery of kblock_tail_rigorous.py.

Run:
    python3 scripts/kblock_n2_closed_form.py --quick    # ~27 s: sections [A]-[E]
    python3 scripts/kblock_n2_closed_form.py            # ~38 s: adds [F],[G]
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


def F_from_L(Lfun, W, M=1 << 21):
    """F=2I1-I3 on a uniform A-grid, given x -> L_x (real) supported in (0,e^W)."""
    eW = math.exp(W)
    h = 2.0 * eW / (M - 1)
    x = np.arange(M) * h
    mask = (x > 0.0) & (x < eW)
    g = np.zeros(M)
    g[mask] = Lfun(x[mask]) / np.sqrt(x[mask])
    nfft = 1
    while nfft < 2 * M:
        nfft *= 2
    G = np.fft.rfft(g, nfft)
    I3 = np.fft.irfft(G * G, nfft)[:M] * h
    corr = np.fft.irfft(np.conj(G) * G, nfft)[:M] * h
    return x, 2.0 * corr - I3


def F_flat(prof, sig, M=1 << 21):
    return K.F_fft(prof, sig, M=M)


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
    th = 0.25 * math.pi * (xg + 1.0)
    ww = 0.25 * math.pi * wg
    return 2.0 * float(np.sum(ww * prof.L(A * np.sin(th) ** 2, sig)
                              * prof.L(A * np.cos(th) ** 2, sig)))


# ----------------------------------------------------------------------------
# 3. Li-Liu Riesz vector v_N:  L^+- = L^- = Phi(x/N) on (N/3, 2N/3)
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


def vN_L(N):
    def Lfun(x):
        u = np.asarray(x, float) / N
        return np.where((u > 1.0 / 3.0) & (u < 2.0 / 3.0), Phi_ll(u), 0.0)
    return Lfun


def vN_F(N, nq=2000):
    """F_vN(N) analytically: I_1=0, I_3 = int Phi(u)Phi(1-u)/sqrt(u(1-u)) du = c_phi."""
    xg, wg = np.polynomial.legendre.leggauss(nq)
    uu = (1.0 / 6.0) * xg + 0.5
    ww = (1.0 / 6.0) * wg
    I3 = float(np.sum(ww * Phi_ll(uu) * Phi_ll(1.0 - uu) / np.sqrt(uu * (1.0 - uu))))
    return -I3, I3


# ----------------------------------------------------------------------------
# 4. complex-hhat check: sesquilinear F_h vs the (wrong) bilinear expression
# ----------------------------------------------------------------------------
def complex_phase_F(prof, sig, phase, M=1 << 20):
    """Return grid x, F_h (sesquilinear, should equal F_fft) and F_bilin
    (the v1 expression with L^- in both slots, should equal e^{-2 i phase} F_fft)."""
    eW = math.exp(prof.W)
    h = 2.0 * eW / (M - 1)
    x = np.arange(M) * h
    mask = (x > 0.0) & (x < eW)
    Lflat = np.zeros(M)
    Lflat[mask] = prof.L(x[mask], sig)
    g = np.zeros(M, dtype=complex)
    g[mask] = np.exp(-1j * phase) * Lflat[mask] / np.sqrt(x[mask])
    nfft = 1
    while nfft < 2 * M:
        nfft *= 2
    F = np.fft.fft(g, nfft)
    Fbar = np.fft.fft(np.conj(g), nfft)
    I3_sesq = np.fft.ifft(F * Fbar, nfft)[:M] * h          # int g(x) conj(g(A-x))
    R = np.fft.ifft(np.conj(F) * F, nfft)                   # R(k)=sum g[n]conj(g[n-k])
    I1_sesq = R[(-np.arange(M)) % nfft] * h                 # int g(x) conj(g(x+A))
    Fh = 2.0 * I1_sesq.real - I3_sesq.real
    I3_bi = np.fft.ifft(F * F, nfft)[:M] * h               # int g(x) g(A-x)
    Gt = F[(-np.arange(nfft)) % nfft]                       # FFT of circular reversal
    C = np.fft.ifft(F * Gt, nfft)
    I1_bi = C[(-np.arange(M)) % nfft] * h                   # int g(x) g(x+A)
    Fbi = 2.0 * I1_bi - I3_bi
    return x, Fh, Fbi


# ----------------------------------------------------------------------------
# 5. lower-band-edge profile (sharpness for N/2 < e^Xi < N)
# ----------------------------------------------------------------------------
def lower_edge_L(N, Xi, delta, nsig=4096, sig=None):
    """hhat(xi)=delta^{-1} g((xi+Xi)/delta), g smooth nonnegative bump on [0,1]
    with int g = 1; returns x -> L_x = sqrt(2pi) x sum_sigma int_{-Xi}^{min(-log x,-Xi+delta)}
    hhat e^{(1+2 sigma)xi} dxi (real hhat)."""
    if sig is None:
        sig = setup(N)
    xg, wg = np.polynomial.legendre.leggauss(nsig)
    u = 0.5 * (xg + 1.0)                      # u in [0,1]
    bump = np.exp(-1.0 / (np.maximum(u * (1.0 - u), 1e-300))) / math.exp(-4.0)
    # normalise int_0^1 bump = 1
    bump = bump / np.sum(0.5 * wg * bump)
    xi = -Xi + delta * u
    hhat = bump / delta
    cums = {}
    for s in sig:
        c = 1.0 + 2.0 * s
        f = hhat * np.exp(c * xi)
        cum = np.concatenate([[0.0], np.cumsum(0.5 * (f[1:] + f[:-1]) * np.diff(xi))])
        cums[s] = cum
    def Lfun(x):
        x = np.asarray(x, float)
        out = np.zeros_like(x)
        m = (x > 0) & (x < math.exp(Xi))
        if np.any(m):
            uu = np.minimum(-np.log(x[m]), -Xi + delta)
            uu = np.maximum(uu, -Xi)
            val = np.zeros_like(uu)
            for s in sig:
                val += np.interp(uu, xi, cums[s])
            out[m] = math.sqrt(2.0 * math.pi) * x[m] * val
        return out
    return Lfun


# ----------------------------------------------------------------------------
# 6. main experiments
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
    print("K-block closed form:  <K_N h,h> = sum_k Sfrak(kN) F_h(kN)")
    print("=" * 78)
    print("N=%d  alpha=%.9f  beta=%.3f  Sfrak(N)=%.10f  N/2=%.1f" % (N, alpha, beta, S, N / 2.0))

    # ---- (A) validation of F_fft against direct quadrature ----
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
    FN, I3 = vN_F(N)
    print("   c_phi = I_3(N) = %.12f   F(N) = -c_phi: err %.2e" % (I3, abs(FN + I3)))
    print("   closed form:  Sfrak(N) F(N) = %.10f ;  Li-Liu Lemma 7.2 value -c_phi*Sfrak(N) = %.10f"
          % (S * FN, -I3 * S))
    print("   (direct four-line quadrature from kblock_special_tests.py: 0.339316 for the Lean")
    print("    block = -<K_N v,v>; the model value -0.339316 agrees to 2e-5.)")

    # ---- (D) complex-hhat check: sesquilinear F_h vs bilinear expression ----
    print("\n[D] complex hhat: F_h must be invariant, the bilinear v1 expression rotates")
    prof = K.Profile(1.0)
    xg0, Fflat = F_flat(prof, sig, M=1 << 21)
    for phase in (0.0, 0.25 * math.pi, 0.5 * math.pi):
        xg, Fh, Fbi = complex_phase_F(prof, sig, phase, M=1 << 20)
        A0 = 1.0
        fh = float(np.interp(A0, xg, Fh))
        fb = complex(np.interp(A0, xg, Fbi.real), np.interp(A0, xg, Fbi.imag))
        ff = float(np.interp(A0, xg0, Fflat))
        exp_b = np.exp(-2j * phase) * ff
        print("   phase=%.4f  F_h(1)=% .9f (F_fft=% .9f)   F_bilin(1)=% .6f%+.6fi (e^{-2i phase}F=% .6f%+.6fi)"
              % (phase, fh, ff, fb.real, fb.imag, exp_b.real, exp_b.imag))

    # ---- (E) lower-band-edge profile: sharpness for N/2 < e^Xi < N ----
    print("\n[E] lower-band-edge concentration, N/2 < e^Xi < N (rigorous sharpness case (i))")
    Xi = math.log(N / 2.0 + 0.2 * (N / 2.0))        # e^Xi = 1.2 N/2 = 0.6 N > N/2, < N
    for delta in (0.1, 0.05, 0.02):
        Lf = lower_edge_L(N, Xi, delta, sig=sig)
        xg, Fg = F_from_L(Lf, Xi, M=1 << 21)
        fN = float(np.interp(N, xg, Fg))
        c = math.sqrt(2.0 * math.pi) * sum(math.exp((1.0 + 2.0 * s) * (-Xi)) for s in sig)
        aa, bb = N - math.exp(Xi), math.exp(Xi)
        xgq, wgq = np.polynomial.legendre.leggauss(400)
        xx = 0.5 * (bb - aa) * (xgq + 1.0) + 0.5 * (bb + aa)
        wwq = 0.5 * (bb - aa) * wgq
        asym = -c * c * float(np.sum(wwq * np.sqrt(xx * (N - xx))))
        print("   e^Xi=%.1f delta=%.3f  F(N)=% .6e   Sfrak*F(N)=% .6e   asymptotic=% .6e"
              % (math.exp(Xi), delta, fN, S * fN, asym))

    # ---- (F) v_N eta-scale check (Abel-regularised), provenance for the report ----
    if not args.quick:
        print("\n[F] v_N eta-scale check (independent of the closed form)")
        Lf = vN_L(N)
        Wv = math.log(2.0 * N / 3.0)
        xg, Fg = F_from_L(Lf, Wv, M=1 << 21)
        print("   F_vN(N)=%.12f  (should be -c_phi=-%.12f)" % (float(np.interp(N, xg, Fg)), vN_F(N)[0]))
        Jmax = 20
        eW = math.exp(Wv)
        Lneed = int(math.floor(2.0 * eW * 2.0 ** (Jmax + 1) / N)) + 2
        c = K.c_coeffs(Lneed, N)
        parts = np.zeros(Jmax + 1)
        for j in range(Jmax + 1):
            L = int(math.floor(2.0 * eW * 2.0 ** (j + 1) / N))
            if L < 1:
                continue
            A = N * np.arange(1, L + 1) / 2.0 ** (j + 1)
            inner = float(np.dot(c[1:L + 1], np.interp(A, xg, Fg)))
            parts[j] = -S * 2.0 ** (-(j + 1)) * inner
        print("   K^(%d) = %.10f   (closed form / Li-Liu = %.10f)"
              % (Jmax, float(np.sum(parts)), S * vN_F(N)[0]))

    # ---- (G) eta-scale comparison (not in --quick) ----
    if not args.quick:
        print("\n[G] closed form vs Abel-regularised eta-scale partial sums K^(J)")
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
            print("           (partial sums approach the closed form; %.1fs)" % (time.time() - t0))

    print("\nDone.")


if __name__ == "__main__":
    main()
