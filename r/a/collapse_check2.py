"""Check the band-limited collapse for the OPTIMAL band-limited psi (L^2 optimum),
using paper-convention g_194 = g_prim + e_chi with TRUE contour integrals.
h_c(t) = (1/sqrt(2pi)) int psi(xi) e^{c xi} e^{i xi t} d xi, psi piecewise constant on cells."""
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
ROOT = K.ROOT
sys.path.insert(0, os.path.join(ROOT, 'audit', 'b'))
import audit_lib as AL


def build_h(psi, xi, w, sigs, ts):
    """exact cell integral: int_{xi-w/2}^{xi+w/2} e^{(c+it)xi} dxi = e^{(c+it)xi} 2 sinh((c+it)w/2)/(c+it)"""
    hs = []
    for sig in sigs:
        s = sig + 1j * ts                                     # (M,)
        E = np.exp(1j * np.outer(ts, xi)) * np.exp(sig * xi)[None, :]
        S = 2.0 * np.sinh(0.5 * np.outer(s, w)) / s[:, None]   # (M, nxi)
        hs.append(((E * S) @ psi) / math.sqrt(2 * math.pi))
    return hs


def lam_table(nmax):
    Lam = np.zeros(nmax + 1)
    for q in K.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam


def evaluate(N, alpha, beta, hs, ts, nmaxD=4000, tag=""):
    p = N // 2; dt = ts[1] - ts[0]
    sigs = (alpha, beta)
    CHI, js = AL.chars()
    s_all = np.concatenate([sigs[a] + 1j * ts for a in (0, 1)])
    h_all = np.concatenate(hs)
    t0 = time.time()
    g = AL.g_imprim_grid(s_all, CHI)              # (n, 48)
    A = g.conj().T @ (np.conj(h_all) / (1 + s_all)) if False else (np.conj(h_all) / (1 + s_all)) @ g
    P = float(2.0 / (p - 1) * np.sum(np.abs(A) ** 2))
    tP = time.time() - t0
    ns = np.arange(2, nmaxD + 1); Lam = lam_table(nmaxD)[2:]
    keep = (Lam > 0) & (np.gcd(ns, N) == 1)
    nsk, lamk = ns[keep], Lam[keep]
    ln = np.log(nsk.astype(float))
    H = np.zeros(len(nsk), np.complex128)
    for a, sig in enumerate(sigs):
        fac = np.conj(hs[a]) / (1 + sig + 1j * ts)
        H += nsk.astype(float) ** (-sig) * np.trapezoid(np.exp(-1j * np.outer(ln, ts)) * fac[None, :], ts, axis=1)
    D = float(np.sum(lamk ** 2 / nsk * np.abs(H) ** 2))
    QK = K.quadK(hs, sigs, ts, N)
    nrm2 = dt * sum(np.sum(np.abs(h) ** 2) for h in hs)
    T = P - D - QK.real
    print(f"  [{tag}] N={N} alpha={alpha} T={ts[-1]:.1f} dt={dt:.3f}: <P>={P:.8f} <D>={D:.8f} "
          f"<P>-<D>={P-D:+.3e}  <K>={QK.real:+.6e}  <T>={T:+.6e}  -<K>={-QK.real:+.6e}  "
          f"<T>/-<K>={T/(-QK.real) if abs(QK.real)>0 else 0:+.5f}  ||h||^2={nrm2:.5f} "
          f"lambda_T={T/nrm2:+.6f}  (g {tP:.1f}s)", flush=True)
    return dict(P=P, D=D, K=QK.real, T=T, nrm2=float(nrm2))


if __name__ == "__main__":
    d = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "opt_l2_best.npz"))
    xi, psi = d['xi'], d['psi']
    N, alpha, beta = int(d['N']), float(d['alpha']), float(d['beta'])
    Xi = float(d['Xi'])
    nxi = len(xi)
    q, wq = np.polynomial.legendre.leggauss(nxi)
    w = wq * Xi                  # quadrature weights = cell measures
    for (T, dt) in [(8.0, 0.025), (10.0, 0.02)]:
        ts = np.arange(-T, T + dt / 2, dt)
        hs = build_h(psi, xi, w, (alpha, beta), ts)
        evaluate(N, alpha, beta, hs, ts, tag=f"optL2 T={T}")
