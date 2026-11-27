"""r/b/scan4.py -- FULL 4-parameter scan (sigma_s, tau_s, sigma_z, tau_z) of the point-value bound
    ||T_N|| >= B_N(s,z) = |E_N(s,zbar)| * 4 Delta * sqrt(sin_s sin_z) / (|1+s||1+zbar|)
No assumption sigma_s = sigma_z.  Basis vectors: s = sig_i + i tau_a (N1 pts), z = sig_j + i tau_b.
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import lib_ptval as L


def scan4(N, alpha, beta=0.125, sigmas=None, nt=13, tmax=3.0, verbose=True):
    p = N // 2
    CHI, _ = lc.char_table(p)
    SN = lc.S_ser(N)
    Dlt = beta - alpha
    dR = L.delta_R(N)
    if sigmas is None:
        sigmas = np.round(np.arange(alpha + 0.010, beta - 0.003, 0.010), 6)
    taus = np.linspace(-tmax, tmax, nt)
    # points: s_k with k = (i,a) ; same set used for both variables
    pts, meta = [], []
    for i, sg in enumerate(sigmas):
        for a, t in enumerate(taus):
            pts.append(complex(sg, t)); meta.append((i, a))
    pts = np.array(pts)
    G = L.g_paper(pts, p, CHI)                      # (npts, nch)
    P = (2.0 / (p - 1.0)) * (G @ G.conj().T)
    W = pts[:, None] + np.conj(pts)[None, :]
    uW, inv = np.unique(np.round(W.ravel(), 12), return_inverse=True)
    Dw = L.D_vec(uW, N)[inv].reshape(W.shape)
    Kw = L.K_split(pts, pts, SN, N, W)
    E = P - Dw - Kw
    sin_all = np.sin(math.pi * (pts.real - alpha) / Dlt)
    fac = 4.0 * Dlt * np.sqrt(np.maximum(sin_all[:, None] * sin_all[None, :], 0.0))
    B = np.abs(E) * fac / (np.abs(1.0 + pts)[:, None] * np.abs(1.0 + np.conj(pts))[None, :])
    out = dict(N=N, p=p, alpha=alpha, sigmas=[float(x) for x in sigmas], npts=len(pts), delta_R=dR)
    k = int(np.argmax(B)); i, j = k // len(pts), k % len(pts)
    out['best'] = dict(s=[float(pts[i].real), float(pts[i].imag)], z=[float(pts[j].real), float(pts[j].imag)],
                       B=float(B[i, j]), absE=float(abs(E[i, j])), ratio=float(B[i, j] / dR))
    # symmetric-real-part restriction
    Msym = B.copy()
    for a in range(len(pts)):
        for b in range(len(pts)):
            if meta[a][0] != meta[b][0]:
                Msym[a, b] = -1
    k2 = int(np.argmax(Msym)); i2, j2 = k2 // len(pts), k2 % len(pts)
    out['best_sym'] = dict(s=[float(pts[i2].real), float(pts[i2].imag)], z=[float(pts[j2].real), float(pts[j2].imag)],
                           B=float(Msym[i2, j2]), ratio=float(Msym[i2, j2] / dR))
    # strictly off-diagonal in tau
    Moff = B.copy()
    for a in range(len(pts)):
        for b in range(len(pts)):
            if abs(pts[a].imag - pts[b].imag) < 0.5:
                Moff[a, b] = -1
    k3 = int(np.argmax(Moff)); i3, j3 = k3 // len(pts), k3 % len(pts)
    out['best_off'] = dict(s=[float(pts[i3].real), float(pts[i3].imag)], z=[float(pts[j3].real), float(pts[j3].imag)],
                           B=float(Moff[i3, j3]), ratio=float(Moff[i3, j3] / dR))
    if verbose:
        print(f"=== N={N} alpha={alpha} 4-param scan: {len(pts)}x{len(pts)} points, delta_R={dR:.4f}")
        print(f"  best (free)      : s={out['best']['s']} z={out['best']['z']} |E|={out['best']['absE']:.3f}"
              f"  B={out['best']['B']:.4f} ratio={out['best']['ratio']:.3f}")
        print(f"  best (sig_s=sig_z): s={out['best_sym']['s']} z={out['best_sym']['z']}"
              f"  B={out['best_sym']['B']:.4f} ratio={out['best_sym']['ratio']:.3f}")
        print(f"  best (|dtau|>=.5) : s={out['best_off']['s']} z={out['best_off']['z']}"
              f"  B={out['best_off']['B']:.4f} ratio={out['best_off']['ratio']:.3f}")
    return out, B, pts


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 194
    alpha = float(sys.argv[2]) if len(sys.argv) > 2 else 0.04
    nt = int(sys.argv[3]) if len(sys.argv) > 3 else 13
    tmax = float(sys.argv[4]) if len(sys.argv) > 4 else 3.0
    out, B, pts = scan4(N, alpha, nt=nt, tmax=tmax)
    tag = f"N{N}_a{alpha:g}"
    np.save(os.path.join(ROOT, 'r', 'b', f'scan4_{tag}.npy'), B)
    json.dump(out, open(os.path.join(ROOT, 'r', 'b', f'scan4_{tag}.json'), 'w'), indent=1)
    print('saved r/b/scan4_%s.{json,npy}' % tag)
