"""FINAL: band-limited optimisation on UNIFORM xi-cells (psi piecewise constant),
then verification of <T h,h> vs -<K h,h> with the PAPER convention g_194 = g_prim + e_chi
(audit/b/audit_lib.py) and TRUE contour integrals."""
import sys, os, math, time, json
import numpy as np
from scipy.linalg import eigh
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
import opt_l2 as OL
ROOT = K.ROOT
sys.path.insert(0, os.path.join(ROOT, 'audit', 'b'))
import audit_lib as AL


def opt_uniform(N=194, alpha=0.06, beta=0.125, T=8.0, dt=0.025, nxi=240):
    Ximax = math.log(N / 2.0)
    Xi = Ximax - 1e-6
    edges = np.linspace(-Xi, Xi, nxi + 1)
    xi = 0.5 * (edges[1:] + edges[:-1])
    w = np.full(nxi, edges[1] - edges[0])
    Mt, ts = OL.Mt_grid(N, alpha, beta, T, dt, xi)
    E = np.exp(2 * alpha * xi) + np.exp(2 * beta * xi)
    ev, evec = eigh(0.5 * (Mt + Mt.conj().T), np.diag(E / w))
    order = np.argsort(ev)
    return dict(xi=xi, w=w, Mt=Mt, ev=ev, evec=evec, order=order, ts=ts, Xi=Xi,
                N=N, alpha=alpha, beta=beta, T=T, dt=dt)


def build_h(psi, xi, w, sigs, ts):
    hs = []
    for sig in sigs:
        s = sig + 1j * ts
        E = np.exp(1j * np.outer(ts, xi)) * np.exp(sig * xi)[None, :]
        S = 2.0 * np.sinh(0.5 * np.outer(s, w)) / s[:, None]
        hs.append(((E * S) @ psi) / math.sqrt(2 * math.pi))
    return hs


def lam_table(nmax):
    Lam = np.zeros(nmax + 1)
    for q in K.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam


def verify(N, alpha, beta, psi, xi, w, T=10.0, dt=0.02, nmaxD=6000, tag=""):
    p = N // 2; sigs = (alpha, beta)
    ts = np.arange(-T, T + dt / 2, dt)
    hs = build_h(psi, xi, w, sigs, ts)
    nrm2 = dt * sum(np.sum(np.abs(h) ** 2) for h in hs)
    nrmP = np.sum(w * (np.exp(2 * alpha * xi) + np.exp(2 * beta * xi)) * np.abs(psi) ** 2)
    s_all = np.concatenate([sigs[a] + 1j * ts for a in (0, 1)])
    h_all = np.concatenate(hs)
    CHI, _ = AL.chars()
    g = AL.g_imprim_grid(s_all, CHI)
    A = (np.conj(h_all) / (1 + s_all)) @ g
    P = float(2.0 / (p - 1) * np.sum(np.abs(A) ** 2))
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
    nrm2s = dt * sum(np.sum(np.abs(h) ** 2) for h in hs)
    Tq = P - D - QK.real
    up = nrmP if nrmP > 0 else 1.0
    print(f"  [{tag}] N={N} alpha={alpha} T={T} dt={dt}: <P>={P:+.6f} <D>={D:+.6f} <P>-<D>={P-D:+.4e} "
          f"<K>={QK.real:+.6e} <T>={Tq:+.6e} -<K>={-QK.real:+.6e} |h|^2_Planch={nrmP:.4f} |h|^2_trunc={nrm2s:.4f} "
          f"lambda_T={Tq/nrmP:+.6f} lambda_K={-QK.real/nrmP:+.6f}", flush=True)
    return dict(P=P, D=D, K=QK.real, T=Tq, nrmP=float(nrmP), nrm_trunc=float(nrm2s))


if __name__ == "__main__":
    t0 = time.time()
    print("=== uniform-cell optimisation ===", flush=True)
    rows = []
    for N in (194, 262, 382):
        for alpha in (0.06,):
            for nxi in (120, 240):
                r = opt_uniform(N=N, alpha=alpha, nxi=nxi)
                j = r['order'][0]
                lam = float(r['ev'][j].real); psi = r['evec'][:, j] / r['w']
                p2 = np.abs(psi) ** 2 * r['w']
                mean = float(np.sum(r['xi'] * p2) / np.sum(p2))
                print(f"  N={N} alpha={alpha} nxi={nxi}  lambda_K={lam:+.5f}  mean xi={mean:+.4f}  [{time.time()-t0:.1f}s]", flush=True)
                rows.append(dict(N=N, alpha=alpha, nxi=nxi, lam=lam, mean=mean))
                if nxi == 240:
                    np.savez(f"r/a/best_{N}_{alpha}.npz", xi=r['xi'], psi=psi, lam=lam, N=N,
                             alpha=alpha, beta=0.125, Xi=r['Xi'])
    print("=== collapse verification (paper convention, true contours) ===", flush=True)
    for N in (194, 262, 382):
        d = np.load(f"r/a/best_{N}_0.06.npz")
        verify(N, 0.06, 0.125, d['psi'], d['xi'], np.full(len(d['xi']), d['xi'][1]-d['xi'][0]),
               T=10.0, dt=0.02, tag=f"N={N}")
    json.dump(rows, open("r/a/final_opt_scan.json", "w"), indent=1)
    print("done", flush=True)
