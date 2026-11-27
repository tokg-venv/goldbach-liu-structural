"""Maximise |<K h,h>|/||h||^2 over ALL band-limited h, i.e. over psi in L^2([-Xi,Xi])
(no smoothness restriction).  Nystrom discretisation: psi piecewise constant on nxi cells;
Q = b^H M b, ||h||^2 = b^H diag(E/w) b with b_k = w_k psi_k."""
import sys, os, math, time
import numpy as np
from scipy.linalg import eigh
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K


def Mt_grid(N, alpha, beta, T, dt, xis):
    M = int(round(2 * T / dt)) + 1
    ts = -T + dt * np.arange(M)
    lags = np.arange(-(M - 1), M) * dt
    syms = {}
    for sa in (alpha, beta):
        for sb in (alpha, beta):
            rho = round(sa + sb, 12)
            if rho not in syms:
                syms[rho] = K.ksymbol(rho, lags, N)
    idx = np.arange(M)[:, None] - np.arange(M)[None, :] + (M - 1)
    Dlist = [K.X1(s + 1j * ts) / (1.0 + s + 1j * ts) for s in (alpha, beta)]
    ph = np.exp(1j * np.outer(ts, xis))
    Ls = [(dt * Dlist[c])[None, :] * np.conj(ph).T * np.exp((alpha, beta)[c] * xis)[:, None] for c in (0, 1)]
    Rs = [(dt * np.conj(Dlist[c]))[:, None] * ph * np.exp((alpha, beta)[c] * xis)[None, :] for c in (0, 1)]
    Mt = np.zeros((len(xis), len(xis)), np.complex128)
    for a in (0, 1):
        for b in (0, 1):
            rho = round((alpha, beta)[a] + (alpha, beta)[b], 12)
            Mt += Ls[a] @ (syms[rho][idx] @ Rs[b])
    return Mt / (2.0 * math.pi), ts


def run(N=194, alpha=0.06, beta=0.125, T=8.0, dt=0.025, nxi=240, verbose=True):
    Ximax = math.log(N / 2.0)
    Xi = Ximax - 1e-6
    q, wq = np.polynomial.legendre.leggauss(nxi)
    xi = Xi * q
    w = wq * Xi
    t0 = time.time()
    Mt, ts = Mt_grid(N, alpha, beta, T, dt, xi)
    E = np.exp(2 * alpha * xi) + np.exp(2 * beta * xi)
    # b = w*psi ; Q = b^H Mt b ; norm = b^H diag(E/w) b
    Dg = np.diag(E / w)
    ev, evec = eigh(0.5 * (Mt + Mt.conj().T), Dg)
    order = np.argsort(ev)
    if verbose:
        print(f"  nxi={nxi} T={T} dt={dt} Xi={Xi:.4f}  eig(lowest)={['%+.4e' % ev[j].real for j in order[:5]]}  [{time.time()-t0:.1f}s]", flush=True)
    return dict(xi=xi, w=w, Mt=Mt, ev=ev, evec=evec, order=order, ts=ts, Xi=Xi, N=N, alpha=alpha, beta=beta)


def psi_from(r, j, fine=40):
    """piecewise-constant psi on the nxi cells, sampled on a finer subgrid (fine per cell)."""
    xi, w, c = r['xi'], r['w'], r['evec'][:, j]
    b = c  # b = w*psi
    psi = b / w
    # cell edges (Gauss-Legendre nodes are interior; approximate cells by midpoints)
    edges = np.concatenate([[xi[0] - (xi[1]-xi[0])/2], 0.5*(xi[1:]+xi[:-1]), [xi[-1] + (xi[-1]-xi[-2])/2]])
    return psi, edges


if __name__ == "__main__":
    print("=== nxi convergence, N=194 alpha=0.06 T=8 dt=0.025 ===")
    res = {}
    for nxi in (120, 240, 480):
        r = run(nxi=nxi)
        res[nxi] = r
    # store best eigenvector info
    r = res[480]
    j = r['order'][0]
    psi, edges = psi_from(r, j)
    p2 = np.abs(psi) ** 2 * r['w']
    mean = float(np.sum(r['xi'] * p2) / np.sum(p2))
    print(f"  best: lam={r['ev'][j].real:+.5e}  |psi|^2 mean xi={mean:+.4f}  mass in [-4.6,-3.6]: "
          f"{np.sum(p2[(r['xi']>-4.6)&(r['xi']<-3.6)])/np.sum(p2):.3f}", flush=True)
    np.savez("r/a/opt_l2_best.npz", xi=r['xi'], psi=psi, lam=r['ev'][j].real, N=r['N'],
             alpha=r['alpha'], beta=r['beta'], T=8.0, dt=0.025, Xi=r['Xi'])
    print("saved r/a/opt_l2_best.npz")
