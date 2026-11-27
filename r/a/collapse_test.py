"""Test the band-limited collapse <T h,h> = -<K h,h> for a genuinely band-limited h
in the PAPER convention g_194 = g_prim + e_chi, using TRUE contour integrals
(audit/a/g_imprim.g_imprim_grid; no Dirichlet series for L'/L)."""
import sys, os, math, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
ROOT = K.ROOT
sys.path.insert(0, os.path.join(ROOT, 'audit', 'a'))
import g_imprim as GI

def flat_top(x, r0=0.4):
    x = np.asarray(x, float); out = np.zeros_like(x)
    m = np.abs(x) <= r0; out[m] = 1.0
    m2 = (np.abs(x) > r0) & (np.abs(x) < 1.0)
    t = (np.abs(x[m2]) - r0) / (1.0 - r0)
    out[m2] = np.exp(-1.0 / (1.0 - t ** 2))
    return out

def make_h(psi_fun, w0, delta, sigs, ts, nq=4001):
    xq = np.linspace(-1, 1, nq)
    xi = w0 + delta * xq
    psi = psi_fun(xq)
    wq = np.full(nq, 2.0 / (nq - 1) * delta)
    # trapezoid weights (psi vanishes to all orders at +-1 -> spectrally accurate)
    hs = []
    for sig in sigs:
        amp = wq * psi * np.exp(sig * xi)
        hs.append((np.exp(1j * np.outer(ts, xi)) @ amp) / math.sqrt(2 * math.pi))
    return hs, psi, xi, wq

def lam_table(nmax):
    Lam = np.zeros(nmax + 1)
    for q in K.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam

def evaluate(N, alpha, beta, hs, ts, nmaxD=3000):
    p = N // 2; dt = ts[1] - ts[0]
    sigs = (alpha, beta)
    CHI, js = K.LC.char_table(p)
    s_all = np.concatenate([sigs[a] + 1j * ts for a in (0, 1)])
    h_all = np.concatenate(hs)
    # ---- P (paper convention)
    t0 = time.time()
    g = GI.g_imprim_grid(s_all, p, CHI)          # (48, n)
    A = (np.conj(h_all) / (1 + s_all)) @ g.T     # (48,)
    P = float(2.0 / (p - 1) * np.sum(np.abs(A) ** 2))
    tP = time.time() - t0
    # ---- D
    ns = np.arange(2, nmaxD + 1); Lam = lam_table(nmaxD)[2:]
    keep = (Lam > 0) & (np.gcd(ns, N) == 1)
    nsk, lamk = ns[keep], Lam[keep]
    ln = np.log(nsk.astype(float))
    H = np.zeros(len(nsk), np.complex128)
    for a, sig in enumerate(sigs):
        fac = np.conj(hs[a]) / (1 + sig + 1j * ts)
        H += nsk.astype(float) ** (-sig) * np.trapezoid(np.exp(-1j * np.outer(ln, ts)) * fac[None, :], ts, axis=1)
    D = float(np.sum(lamk ** 2 / nsk * np.abs(H) ** 2))
    # ---- K
    QK = K.quadK(hs, sigs, ts, N)
    nrm2 = dt * sum(np.sum(np.abs(h) ** 2) for h in hs)
    return dict(P=P, D=D, K=QK.real, T=P - D - QK.real, nrm2=float(nrm2), tP=tP)

if __name__ == "__main__":
    N = 194; alpha, beta = 0.06, 0.125
    T, dt = 12.0, 0.025
    ts = np.arange(-T, T + dt / 2, dt)
    w0 = math.log(math.pi / N)
    print(f"N={N} alpha={alpha} T={T} dt={dt}  w0={w0:.4f}  log(N/2)={math.log(N/2):.4f}")
    for delta in (0.20, 0.35, 0.42):
        for r0 in (0.3, 0.6):
            hs, psi, xi, wq = make_h(lambda x: flat_top(x, r0), w0, delta, (alpha, beta), ts)
            r = evaluate(N, alpha, beta, hs, ts)
            print(f"  delta={delta:.2f} r0={r0:.1f}  <P>={r['P']:.6f} <D>={r['D']:.6f} "
                  f"<K>={r['K']:+.6e} <T>={r['T']:+.6e}  -<K>={-r['K']:+.4e}  "
                  f"lambda_T=<T>/||h||^2={r['T']/r['nrm2']:+.4e}  ||h||^2={r['nrm2']:.4f} "
                  f"(g eval {r['tP']:.1f}s)", flush=True)
