"""Decisive check of the band-limited collapse for the SMOOTH optimal band-limited h
(psi supported in [w0-delta, w0+delta], delta=0.42 < log(pi/2)=0.451 => admissible).
Paper convention g_194 = g_prim + e_chi (audit/b/audit_lib.py), TRUE contour integrals."""
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
import opt as O
ROOT = K.ROOT
sys.path.insert(0, os.path.join(ROOT, 'audit', 'b'))
import audit_lib as AL


def make(u):
    """psi on fine uniform xi-grid from the Opt basis."""
    xq = np.linspace(-1, 1, u['nq'])
    psi = u['o'].psi_of(u['c'], xq)
    return xq, psi


def h_lines(xq, psi, o, ts):
    xi = o.center + o.delta * xq
    wq = np.full(len(xq), 2.0 / (len(xq) - 1) * o.delta)
    hs = []
    for sig in o.sigs:
        amp = wq * psi * np.exp(sig * xi)
        hs.append((np.exp(1j * np.outer(ts, xi)) @ amp) / math.sqrt(2 * math.pi))
    return hs


def lam_table(nmax):
    Lam = np.zeros(nmax + 1)
    for q in K.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam


def evaluate(N, alpha, beta, hs, ts, nmaxD=8000):
    p = N // 2; dt = ts[1] - ts[0]
    sigs = (alpha, beta)
    CHI, _ = AL.chars()
    s_all = np.concatenate([sigs[a] + 1j * ts for a in (0, 1)])
    h_all = np.concatenate(hs)
    t0 = time.time()
    g = AL.g_imprim_grid(s_all, CHI)
    A = dt * ((np.conj(h_all) / (1 + s_all)) @ g)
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
    nrm_tr = dt * sum(np.sum(np.abs(h) ** 2) for h in hs)
    return dict(P=P, D=D, K=QK.real, T=P - D - QK.real, nrm_tr=float(nrm_tr), tP=tP)


if __name__ == "__main__":
    N, alpha, beta = 194, 0.06, 0.125
    o = O.Opt(N=N, alpha=alpha, delta=0.42, Pdeg=40, center=None, nxi=240)
    ev, evec, tops = o.solve()
    lamK, c = tops[0]
    print(f"eigenproblem: lam_K = {lamK:+.5f}  Xi={o.Xi:.4f} (max {o.Ximax:.4f}) admissible={o.admissible}")
    xq = np.linspace(-1, 1, 4001)
    psi = o.psi_of(c, xq)
    print(f"psi: max|psi|={np.abs(psi).max():.4f}  int|psi|^2 E = {np.trapezoid(np.abs(psi)**2*(np.exp(2*alpha*(o.center+o.delta*xq))+np.exp(2*beta*(o.center+o.delta*xq))), xq)*o.delta:.5f}")
    for (T, dt) in [(10.0, 0.025), (14.0, 0.018), (18.0, 0.014)]:
        ts = np.arange(-T, T + dt / 2, dt)
        hs = h_lines(xq, psi, o, ts)
        nmax = max(abs(h).max() for h in hs)
        r = evaluate(N, alpha, beta, hs, ts)
        print(f"  T={T:4.1f} dt={dt:.3f}: <P>={r['P']:+.6f} <D>={r['D']:+.6f} <P>-<D>={r['P']-r['D']:+.4e} "
              f"<K>={r['K']:+.6e} <T>={r['T']:+.6e} -<K>={-r['K']:+.6e} |h|^2_tr={r['nrm_tr']:.5f} "
              f"lambda_T={r['T']/1.0:+.5f} lambda_K={-r['K']:+.5f} max|h|={nmax:.3e} [g {r['tP']:.1f}s]", flush=True)
