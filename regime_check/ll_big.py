"""
ll_big.py -- block-wise construction of the discretised Li-Liu operator for large N = 2p,
             and spectral measurements (both ends of the spectrum via Lanczos).

Same operator as ll_op.build (verified against it at N=194), but fills D and K row-block
by row-block so that peak memory stays at ~5 dense matrices.

Self-test:  ./.venv/bin/python regime_check/ll_big.py
"""
import sys, os, math, time, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
sys.path.insert(0, HERE)
import ll_core as L
import ll_kernel as K
from ll_op import A_paper, Nterms_for, PN_correct, D_correct
from scipy.special import gamma as Gamma
from scipy.sparse.linalg import eigsh
from scipy.linalg import eigvalsh


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def build_big(N, alpha, beta, T, dt=None, Nt=None, blk=256, verbose=False):
    p = N // 2
    if dt is None:
        dt = alpha / 2.0
    if Nt is None:
        Nt = Nterms_for(T)
    ts = np.arange(-T, T + 1e-9, dt)
    nt = len(ts)
    pts = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    npts = 2 * nt
    SN = L.S_ser(N)
    t0 = time.time()
    block = max(1, min(32, int(4e6 / (p * Nt))))
    A = A_paper(pts, p, Nt=Nt, block=block)
    if verbose:
        print(f"    A done: npts={npts} p={p} Nt={Nt} block={block} [{time.time() - t0:.0f}s]", flush=True)
    P = (2.0 / (p - 1)) * (A.T @ A.conj())
    del A
    dts = np.arange(-(nt - 1), nt) * dt
    sg = (alpha, beta)
    tabs = {}
    for a in range(2):
        for b in range(2):
            r = sg[a] + sg[b]
            key = round(r, 12)
            if key not in tabs:
                wv = r + 1j * dts
                tabs[key] = (D_correct(wv, N), PN_correct(wv, N), K.vzeta(wv), r)
    if verbose:
        print(f"    tables done [{time.time() - t0:.0f}s]", flush=True)
    D = np.empty((npts, npts), dtype=np.complex128)
    Km = np.empty((npts, npts), dtype=np.complex128)
    jj = np.arange(nt)[None, :]
    lN = math.log(N)
    for a in range(2):
        for i0 in range(a * nt, (a + 1) * nt, blk):
            i1 = min(i0 + blk, (a + 1) * nt)
            ii = np.arange(i0, i1)[:, None] - a * nt
            kdx = (ii - jj) + (nt - 1)
            s = pts[i0:i1, None]
            for b in range(2):
                rkey = round(sg[a] + sg[b], 12)
                zc = np.conj(pts[b * nt:(b + 1) * nt])[None, :]
                sl = (slice(i0, i1), slice(b * nt, (b + 1) * nt))
                W = s + zc
                dT, pT, zT, r = tabs[rkey]
                D[sl] = dT[kdx]
                Gm = (Gamma(0.5 - s) * Gamma(W) / Gamma(0.5 + zc)
                      + Gamma(0.5 - zc) * Gamma(W) / Gamma(0.5 + s)
                      - Gamma(0.5 - s) * Gamma(0.5 - zc) / Gamma(1 - W))
                Km[sl] = np.exp(-lN * W) * (SN * zT[kdx]) * pT[kdx] * Gm
    del tabs
    if verbose:
        print(f"    D,K done [{time.time() - t0:.0f}s]", flush=True)
    E = P - D
    E -= Km
    c1 = np.abs(1.0 + pts)
    wt = dt / np.outer(c1, c1)
    for X in (P, D, Km, E):
        X *= wt
    return dict(N=N, p=p, alpha=alpha, beta=beta, T=T, dt=dt, nt=nt, npts=npts, ts=ts,
                P=P, D=D, K=Km, E=E, SN=SN, Nt=Nt)


def extremes(M, k=3, ncv=40, tol=1e-11, vec=False):
    n = M.shape[0]
    k = min(k, n - 2)
    kw = dict(k=k, tol=tol, ncv=min(n, ncv))
    if vec:
        hi, Vh = eigsh(M, which='LA', **kw)
        return float(hi.max()), Vh[:, np.argmax(hi)]
    hi = eigsh(M, which='LA', return_eigenvectors=False, **kw)
    lo = eigsh(M, which='SA', return_eigenvectors=False, **kw)
    return float(hi.max()), float(lo.min())


def selftest():
    import ll_op as O
    r1 = O.build(194, 0.06, beta=0.125, T=6.0, dt=0.03)
    r2 = build_big(194, 0.06, beta=0.125, T=6.0, dt=0.03)
    ok = True
    for nm in ('P', 'D', 'K', 'E'):
        e = np.max(np.abs(r1[nm] - r2[nm])) / np.max(np.abs(r1[nm]))
        print(f"  [{'PASS' if e < 1e-12 else 'FAIL'}] {nm}: blockwise vs ll_op rel {e:.2e}")
        ok &= e < 1e-12
    M = r2['E']
    ev = np.linalg.eigvalsh(M)
    hi, lo = extremes(M)
    print(f"  [{'PASS' if abs(hi - ev[-1]) < 1e-8 and abs(lo - ev[0]) < 1e-8 else 'FAIL'}] "
          f"Lanczos ends ({hi:.9f},{lo:.9f}) vs dense ({ev[-1]:.9f},{ev[0]:.9f})")
    ok &= abs(hi - ev[-1]) < 1e-8 and abs(lo - ev[0]) < 1e-8
    print("== " + ("ALL PASS" if ok else "SOME FAILED") + " ==")


if __name__ == "__main__":
    selftest()
