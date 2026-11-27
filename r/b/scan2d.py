"""r/b/scan2d.py -- 2D scan of the point-value lower bound over (s,z) in the strip,
AVOIDING the diagonal z = s (which is the worst direction).

  ||T_N|| >= B_N(s,z) = |E_N(s,zbar)| * 4 Delta * sqrt(sin(pi(sig_s-a)/D) sin(pi(sig_z-a)/D))
                        / (|1+s| |1+zbar|)

Usage:  python r/b/scan2d.py N alpha [ntau] [taumax]
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path:
        sys.path.insert(0, d)
import ll_core as lc
import lib_ptval as L


def scan(N, alpha, beta=0.125, nt=41, tmax=4.0, sig_s=None, sig_z=None, use_B=False, verbose=True):
    p = N // 2
    assert 2 * p == N
    CHI, _ = lc.char_table(p)
    SN = lc.S_ser(N)
    Dlt = beta - alpha
    sig_c = (alpha + beta) / 2.0
    if sig_s is None: sig_s = sig_c
    if sig_z is None: sig_z = sig_c
    taus = np.linspace(-tmax, tmax, nt)
    s_arr = sig_s + 1j * taus
    z_arr = sig_z + 1j * taus
    # g values
    Gs = L.g_paper(s_arr, p, CHI)                   # (nt, nch)
    Gz = L.g_paper(z_arr, p, CHI)
    P = (2.0 / (p - 1.0)) * (Gs @ Gz.conj().T)      # (nt,nt) = P_N(s_i, zbar_j)
    # w = s_i + zbar_j = (sig_s+sig_z) + i (tau_i - tau_j): dtau = tau_i - tau_j (Toeplitz)
    dtau = taus[:, None] - taus[None, :]
    W = (sig_s + sig_z) + 1j * dtau
    uW, inv = np.unique(np.round(W.ravel(), 12), return_inverse=True)
    Dw = L.D_vec(uW, N)[inv].reshape(W.shape)
    Kw = L.K_split(s_arr, z_arr, SN, N, W, use_B=use_B)
    E = P - Dw - Kw
    # bound
    sin_s = np.sin(math.pi * (sig_s - alpha) / Dlt)
    sin_z = np.sin(math.pi * (sig_z - alpha) / Dlt)
    fac = 4.0 * Dlt * math.sqrt(max(sin_s * sin_z, 0.0))
    B = np.abs(E) * fac / (np.abs(1.0 + s_arr)[:, None] * np.abs(1.0 + np.conj(z_arr))[None, :])
    dR = L.delta_R(N)
    out = dict(N=N, p=p, alpha=alpha, beta=beta, sig_s=sig_s, sig_z=sig_z, nt=nt, tmax=tmax,
               delta_R=dR, fac4D=fac)
    i, j = np.unravel_index(np.argmax(B), B.shape)
    out['best'] = dict(tau_s=float(taus[i]), tau_z=float(taus[j]), B=float(B[i, j]),
                       absE=float(abs(E[i, j])), P=float(abs(P[i, j])), D=float(abs(Dw[i, j])),
                       K=float(abs(Kw[i, j])), ratio=float(B[i, j] / dR))
    diag = np.array([B[k, k] for k in range(nt)])
    out['diag_best'] = dict(B=float(diag.max()), tau=float(taus[int(np.argmax(diag))]),
                            ratio=float(diag.max() / dR))
    # best on the off-diagonal band |tau_s - tau_z| >= 0.5
    M = B.copy()
    M[np.abs(dtau) < 0.5] = -1
    i2, j2 = np.unravel_index(np.argmax(M), M.shape)
    out['best_off05'] = dict(tau_s=float(taus[i2]), tau_z=float(taus[j2]), B=float(M[i2, j2]),
                             ratio=float(M[i2, j2] / dR))
    # top list
    order = np.argsort(B, axis=None)[::-1][:12]
    out['top'] = [dict(tau_s=float(taus[k // nt]), tau_z=float(taus[k % nt]), B=float(B.ravel()[k]),
                       ratio=float(B.ravel()[k] / dR)) for k in order]
    if verbose:
        print(f"=== N={N} p={p} alpha={alpha} sigma_c=({sig_s},{sig_z}) Delta={Dlt:.4f} 4Delta={fac:.4f}"
              f"  delta_R={dR:.4f}")
        print(f"  best over grid:   tau_s={out['best']['tau_s']:+.2f} tau_z={out['best']['tau_z']:+.2f}"
              f"  |E|={out['best']['absE']:.3f}  B={out['best']['B']:.4f}  B/delta_R={out['best']['ratio']:.3f}")
        print(f"  best on diagonal: tau={out['diag_best']['tau']:+.2f}  B={out['diag_best']['B']:.4f}"
              f"  B/delta_R={out['diag_best']['ratio']:.3f}")
        print(f"  best OFF-diag |dtau|>=0.5: tau_s={out['best_off05']['tau_s']:+.2f} tau_z={out['best_off05']['tau_z']:+.2f}"
              f"  B={out['best_off05']['B']:.4f}  ratio={out['best_off05']['ratio']:.3f}")
        print("  top 12:")
        for r in out['top']:
            print(f"     tau_s={r['tau_s']:+6.2f} tau_z={r['tau_z']:+6.2f}   B={r['B']:.4f}  ratio={r['ratio']:.3f}")
    return out, B, taus


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 194
    alpha = float(sys.argv[2]) if len(sys.argv) > 2 else 0.04
    nt = int(sys.argv[3]) if len(sys.argv) > 3 else 41
    tmax = float(sys.argv[4]) if len(sys.argv) > 4 else 4.0
    out, B, taus = scan(N, alpha, nt=nt, tmax=tmax)
    tag = f"N{N}_a{alpha:g}"
    np.save(os.path.join(ROOT, 'r', 'b', f'scan2d_{tag}.npy'), B)
    json.dump(out, open(os.path.join(ROOT, 'r', 'b', f'scan2d_{tag}.json'), 'w'), indent=1)
    print('saved r/b/scan2d_%s.{json,npy}' % tag)
