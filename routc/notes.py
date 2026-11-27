"""
routc/notes.py -- Route C: numerical probes for transplanting the Li-Liu machine.

Probe 1 (bottleneck): compare  ||P_N|| = (2/phi(N)) * lam_max Gram(F_chi),
where Gram(F)_{chi psi} = int_{Gamma_N} F_chi(s)/(1+s) * conj(F_psi(s)/(1+s)) |ds|,
F_chi(s) = (Dirichlet series of f, twisted by chi) evaluated at 1/2+s.

Three arithmetic functions on the SAME strip (beta=1/8, s=sigma+it, weight 1/(1+s)):
    f = Lambda  <-> F_chi = L'/L(1/2+s, chi)    (Goldbach; paper's P_N)
    f = d       <-> F_chi = L(1/2+s, chi)^2    (additive divisor problem)
    f = a_n     <-> F_chi = L(1/2+s, chi)      ("coefficients of an L-function")
Reference values to reproduce (main report S2.3, N=194, beta=1/8, T=15, dt=0.0125):
    ||P_Lambda|| = 13.186 (p=97), 15.116 (p=199);  tr = 82.06, 96.17.

Implementation note: ll_core.hurwitz is vectorised over the *second* argument only,
which makes the O(#pts) loop slow.  Here hurwitz is vectorised over BOTH arguments
(s array x a array -> matrix), which is ~100x faster; formula identical to ll_core's
Euler-Maclaurin.  Run: ./.venv/bin/python routc/notes.py
"""
import sys, os, math, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import ll_core as C

B = C._B
FACT = [math.factorial(2 * k) for k in range(21)]


def hurwitz2d(s, a, N=64, K=20):
    """zeta(s, a) for s (M,) complex and a (L,) real -> (M, L). Same EM scheme as ll_core.hurwitz."""
    s = np.atleast_1d(np.asarray(s, dtype=np.complex128))[:, None]
    a = np.atleast_1d(np.asarray(a, dtype=np.float64))[None, :]
    tot = np.zeros((s.shape[0], a.shape[1]), dtype=np.complex128)
    for n in range(N):
        tot += (a + n) ** (-s)
    w = a + N
    tot += w ** (1 - s) / (s - 1) + 0.5 * w ** (-s)
    rs = np.ones_like(s)
    for k in range(1, K + 1):
        m = 2 * k - 1
        rs = np.full_like(s, s) if k == 1 else rs * (s + (m - 2)) * (s + (m - 1))
        tot += float(B[2 * k]) / FACT[k] * rs * w ** (-s - 2 * k + 1)
    return tot


def hurwitz2d_d(s, a, h=1e-6, **kw):
    return (hurwitz2d(np.asarray(s) + h, a, **kw) - hurwitz2d(np.asarray(s) - h, a, **kw)) / (2 * h)


def char_table_odd(p):
    CHI, js = C.char_table(p)
    return CHI, js


def series_at(F_kind, p, s_arr):
    """Return (M, nchar) array of F_chi(1/2+s) for s_arr of strip points."""
    CHI, js = char_table_odd(p)
    av = np.arange(1, p) / p
    ss = 0.5 + np.asarray(s_arr, dtype=np.complex128)
    Z = hurwitz2d(ss, av)                      # (M, p-1)
    L = (p ** (-ss))[:, None] * (Z @ CHI.T)    # (M, nchar)
    if F_kind == "Lambda":
        Zd = hurwitz2d_d(ss, av)
        Lp = (p ** (-ss))[:, None] * (Zd @ CHI.T) - math.log(p) * L
        return Lp / L
    if F_kind == "d":
        return L * L
    if F_kind == "an":
        return L
    raise ValueError(F_kind)


def gram_stats(F_kind, p, alpha, beta=0.125, T=15.0, dt=0.0125):
    ts = np.arange(-T, T + 1e-9, dt)
    pts = np.array([complex(sg, t) for sg in (alpha, beta) for t in ts])
    Bm = series_at(F_kind, p, pts) / (1 + pts)[:, None]      # (M, nchar)
    G = dt * (Bm.T @ Bm.conj())                              # (nchar, nchar), Hermitian PSD
    ev = np.linalg.eigvalsh(G)[::-1].real
    phi = len(C.char_table(p)[1])
    return dict(normP=float(2.0 / phi * ev[0]),
                trP=float(2.0 / phi * ev.sum()),
                effrank=float(ev.sum() ** 2 / (ev ** 2).sum()))


def sanity():
    """ll_core.hurwitz vs hurwitz2d on a few points."""
    av = np.arange(1, 97) / 97.0
    s = np.array([0.6 + 3.1j, 0.55 - 12j])
    A = hurwitz2d(s, av)
    Bm = np.array([C.hurwitz(complex(z), av) for z in s])
    print("  [sanity] hurwitz2d vs ll_core.hurwitz: %.2e" % np.max(np.abs(A - Bm)))


if __name__ == "__main__":
    print("== Route C / notes.py ==")
    sanity()
    print("-- probe 1: ||P_N|| = (2/phi) lam_max Gram(F_chi),  beta=1/8 --")
    print("   reference (main report): Lambda, alpha=.06, T=15, dt=.0125 -> p=97: 13.186, p=199: 15.116")
    res = {}
    for p in (97, 199):
        res[p] = {}
        for kind in ("Lambda", "d", "an"):
            res[p][kind] = {}
            for alpha in (0.10, 0.06, 0.04):
                st = gram_stats(kind, p, alpha)
                res[p][kind][alpha] = st
                print("  p=%3d N=%3d %-6s alpha=%.2f  ||P||=%9.4f  trP=%11.4f  effrank=%6.2f"
                      % (p, 2 * p, kind, alpha, st["normP"], st["trP"], st["effrank"]))
    print("-- probe 2: stability (p=97) --")
    for kind in ("Lambda", "d"):
        for T in (10.0, 15.0, 20.0):
            for dt in (0.025, 0.0125):
                st = gram_stats(kind, 97, 0.06, T=T, dt=dt)
                print("  %-6s T=%4.1f dt=%.4f  ||P||=%9.4f" % (kind, T, dt, st["normP"]))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "probe1.json"), "w") as fh:
        json.dump(res, fh, indent=1)
    print("done")
