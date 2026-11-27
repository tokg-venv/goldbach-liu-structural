"""r/b/scan_sigma.py -- 3-parameter scan (sigma, tau_s, tau_z) of the point-value bound.
sigma_s = sigma_z = sigma (real parts equal), tau_s, tau_z free.  Reports global best and best
with |tau_s - tau_z| >= 0.5 (genuinely off-diagonal in the imaginary direction).
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import lib_ptval as L


def scan3(N, alpha, beta=0.125, sigmas=None, nt=49, tmax=6.0, use_B=False, verbose=True):
    p = N // 2
    CHI, _ = lc.char_table(p)
    SN = lc.S_ser(N)
    Dlt = beta - alpha
    if sigmas is None:
        sigmas = np.arange(alpha + 0.005, beta - 0.002, 0.005)
    taus = np.linspace(-tmax, tmax, nt)
    s_base = 1j * taus
    dR = L.delta_R(N)
    rows = []
    for sg in sigmas:
        s_arr = sg + s_base
        G = L.g_paper(s_arr, p, CHI)                     # (nt, nch)
        P = (2.0 / (p - 1.0)) * (G @ G.conj().T)         # P_N(s_i, zbar_j) with same sigma
        dtau = taus[:, None] - taus[None, :]
        W = 2.0 * sg + 1j * dtau
        uW, inv = np.unique(np.round(W.ravel(), 12), return_inverse=True)
        import time as _t; _t0 = _t.time()
        Dw = L.D_vec(uW, N)[inv].reshape(W.shape)
        if os.environ.get('TIMING'): print(f'   sigma={sg:.3f} D {_t.time()-_t0:.1f}s', flush=True)
        Kw = L.K_split(s_arr, s_arr, SN, N, W, use_B=use_B)
        E = P - Dw - Kw
        sin_s = math.sin(math.pi * (sg - alpha) / Dlt)
        fac = 4.0 * Dlt * sin_s
        B = np.abs(E) * fac / (np.abs(1.0 + s_arr)[:, None] * np.abs(1.0 + np.conj(s_arr))[None, :])
        # diag (z = s) and off-diag
        diag = np.array([B[k, k] for k in range(nt)])
        k = int(np.argmax(B)); i, j = k // nt, k % nt
        M = B.copy(); M[np.abs(dtau) < 0.5] = -1
        k2 = int(np.argmax(M)); i2, j2 = k2 // nt, k2 % nt
        rows.append(dict(sigma=float(sg), fac=float(fac),
                         best=dict(ts=float(taus[i]), tz=float(taus[j]), B=float(B[i, j]),
                                   absE=float(abs(E[i, j])), ratio=float(B[i, j] / dR)),
                         diag=dict(t=float(taus[int(np.argmax(diag))]), B=float(diag.max()),
                                   ratio=float(diag.max() / dR)),
                         off=dict(ts=float(taus[i2]), tz=float(taus[j2]), B=float(M[i2, j2]),
                                  ratio=float(M[i2, j2] / dR))))
    gbest = max(rows, key=lambda r: r['best']['B'])
    goff = max(rows, key=lambda r: r['off']['B'])
    gdiag = max(rows, key=lambda r: r['diag']['B'])
    out = dict(N=N, p=p, alpha=alpha, beta=beta, delta_R=dR, rows=rows,
               global_best=gbest, global_off=goff, global_diag=gdiag)
    if verbose:
        print(f"=== N={N} alpha={alpha}  delta_R={dR:.4f}  (sigma grid {sigmas[0]:.3f}..{sigmas[-1]:.3f})")
        print(f"  GLOBAL best : sigma={gbest['sigma']:.3f} tau_s={gbest['best']['ts']:+.2f} tau_z={gbest['best']['tz']:+.2f}"
              f"  |E|={gbest['best']['absE']:.3f}  B={gbest['best']['B']:.4f}  ratio={gbest['best']['ratio']:.3f}")
        print(f"  best OFF    : sigma={goff['sigma']:.3f} tau_s={goff['off']['ts']:+.2f} tau_z={goff['off']['tz']:+.2f}"
              f"  B={goff['off']['B']:.4f}  ratio={goff['off']['ratio']:.3f}")
        print(f"  best DIAG   : sigma={gdiag['sigma']:.3f} tau={gdiag['diag']['t']:+.2f}"
              f"  B={gdiag['diag']['B']:.4f}  ratio={gdiag['diag']['ratio']:.3f}")
        print("  per-sigma profile (sigma: fac, |E| at best, B_best, B_diag, B_off):")
        for r in rows:
            print(f"    sigma={r['sigma']:.3f} fac={r['fac']:.3f} |E|max={r['best']['absE']:8.3f}"
                  f"  B_best={r['best']['B']:.4f} B_diag={r['diag']['B']:.4f} B_off={r['off']['B']:.4f}")
    return out


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 194
    alpha = float(sys.argv[2]) if len(sys.argv) > 2 else 0.04
    nt = int(sys.argv[3]) if len(sys.argv) > 3 else 49
    tmax = float(sys.argv[4]) if len(sys.argv) > 4 else 6.0
    out = scan3(N, alpha, nt=nt, tmax=tmax)
    tag = f"N{N}_a{alpha:g}"
    json.dump(out, open(os.path.join(ROOT, 'r', 'b', f'scan3_{tag}.json'), 'w'), indent=1)
    print('saved r/b/scan3_%s.json' % tag)
