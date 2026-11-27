"""h2/b/band2.py -- frequency-band compression norms (CORRECT normalisation) of T_N and its parts.

Inner product on the 2-line grid: <x,y> = dt * sum_i conj(x_i) y_i.
Stored operator matrix M satisfies (T h) = M h  and  Rayleigh = h^H M h / h^H h.
'Admissible' H^2 sub-basis (one complex vector per DFT frequency bin):
    b_k = ( e^{alpha xi_k} e^{i xi_k t}, e^{beta xi_k} e^{i xi_k t} ) / ||.||_euclid
so B^H B = I and the compression matrix on a band is A = B^H X B; its eigenvalues are
the Rayleigh quotients of X over that band-limited class.
'Naive' subspace: per-line DFT mask (both lines independent), Euclidean orthonormal projection.
"""
import numpy as np, math, os, json, sys


def load(tag):
    ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    return np.load(os.path.join(ROOT, 'h2', 'b', 'data', tag + '.npz'))


def grids(nt, dt):
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    t = dt * np.arange(nt)
    return xi, t


def adm_basis(alpha, beta, xi, t, mask):
    """columns Euclidean-normalised; returns (2nt x m) and the selected bin indices."""
    idx = np.where(mask(xi))[0]
    cols = []
    for k in idx:
        x = float(xi[k])
        b = np.concatenate([math.exp(alpha * x) * np.exp(1j * x * t),
                            math.exp(beta * x) * np.exp(1j * x * t)])
        b = b / np.linalg.norm(b)
        cols.append(b)
    B = np.array(cols).T if cols else np.zeros((2 * len(t), 0), complex)
    return B, idx


def naive_proj(nt, dt, mask):
    F = np.fft.fft(np.eye(nt), axis=0)
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    m = mask(xi).astype(float)
    P = (F.conj().T * m[None, :]) @ F / nt
    big = np.zeros((2 * nt, 2 * nt), complex)
    big[:nt, :nt] = P
    big[nt:, nt:] = P
    return big


def opts(X, B):
    """eigenvalues of compressed operator B^H X B (B columns Euclidean-orthonormal)."""
    if B.shape[1] == 0:
        return np.zeros(0)
    A = B.conj().T @ X @ B
    A = 0.5 * (A + A.conj().T)
    return np.linalg.eigvalsh(A)


def sq_norm(X, B):
    if B.shape[1] == 0:
        return 0.0
    return float(np.abs(opts(X, B)).max())


def rect_norm(X, B1, B2):
    if B1.shape[1] == 0 or B2.shape[1] == 0:
        return 0.0
    return float(np.linalg.svd(B1.conj().T @ X @ B2, compute_uv=False)[0])


def vec_coeff(v, nt):
    """Fourier coefficients a_k = (1/nt) sum_j v_j e^{-i xi_k t_j} (so v_j = sum_k a_k e^{i xi_k t_j})."""
    return np.fft.fft(v, axis=0) / nt


def adm_project(v, nt, dt, alpha, beta, xi):
    """least-squares projection of the 2-line vector onto the admissible subspace (all bins)."""
    a = vec_coeff(v[:nt], nt)    # coefficients of line alpha
    b = vec_coeff(v[nt:], nt)    # coefficients of line beta
    ea = np.exp(alpha * xi); eb = np.exp(beta * xi)
    psi = (ea * a + eb * b) / (ea ** 2 + eb ** 2)
    vl = np.concatenate([psi * ea, psi * eb])
    r = v - vl
    return vl, r, psi


def main():
    tag = sys.argv[1]
    d = load(tag)
    N = int(d['N']); alpha = float(d['alpha']); beta = float(d['beta'])
    s = d['s']; dt = float(d['dt']); n = len(s); nt = n // 2
    M = d['M']
    parts = {}
    for key, nm in (('MP', 'P'), ('MD', '-D'), ('MK', '-K')):
        if key in d.files:
            parts[nm] = d[key]
    if '-D' in parts and '-K' in parts:
        parts['-(D+K)'] = parts['-D'] + parts['-K']
        parts['P-D'] = parts['P'] + parts['-D']     # P - D
    parts['T'] = M
    X0 = math.log(N / 2.0); X1 = math.log(N)
    xi, t = grids(nt, dt)
    dxi = float(xi[1])
    print(f'=== {tag}: N={N} alpha={alpha:.6f} beta={beta:.6f} dt={dt} n={n} nt={nt} dxi={dxi:.4f} '
          f'log(N/2)={X0:.4f} logN={X1:.4f}', flush=True)

    masks = {
        'all': (lambda x: np.ones_like(x, bool)),
        'low[0,X0)': (lambda x: np.abs(x) < X0),
        'core[X0,X0+2]': (lambda x: (np.abs(x) >= X0) & (np.abs(x) <= X0 + 2)),
        'high[X0,inf)': (lambda x: np.abs(x) >= X0),
    }
    res = dict(tag=tag, N=N, alpha=alpha, beta=beta, dt=dt, nt=nt, dxi=dxi, logN2=X0, logN=X1,
               full_norms={}, bands={})
    for nm, X in parts.items():
        res['full_norms'][nm] = float(np.abs(np.linalg.eigvalsh(X)).max())
    print('full norms:', {k: round(v, 6) for k, v in res['full_norms'].items()}, flush=True)

    for bname, mf in masks.items():
        B, idx = adm_basis(alpha, beta, xi, t, mf)
        Pn = naive_proj(nt, dt, mf)
        row = {'n_modes': int(B.shape[1]), 'adm': {}, 'naive': {}}
        for nm, X in parts.items():
            row['adm'][nm] = sq_norm(X, B)
            row['naive'][nm] = float(np.abs(np.linalg.eigvalsh(0.5 * ((Pn @ X @ Pn) + (Pn @ X @ Pn).conj().T))).max())
        res['bands'][bname] = row
        print(f'{bname:>14s} modes={B.shape[1]:3d} adm=' +
              ' '.join(f'{k}:{v:.4f}' for k, v in row['adm'].items()) +
              ' | naive T,P,DK=' + ' '.join(f'{row['naive'][k]:.4f}' for k in ('T', 'P', '-(D+K)') if k in row['naive']), flush=True)

    # block structure low/high
    BL, iL = adm_basis(alpha, beta, xi, t, masks['low[0,X0)'])
    BH, iH = adm_basis(alpha, beta, xi, t, masks['high[X0,inf)'])
    blocks = {}
    for nm, X in parts.items():
        blocks[nm] = dict(LL=sq_norm(X, BL), HH=sq_norm(X, BH), LH=rect_norm(X, BL, BH))
    res['blocks'] = blocks
    print('blocks (LL, HH, LH):', {k: {kk: round(vv, 4) for kk, vv in v.items()} for k, v in blocks.items()}, flush=True)

    # top eigenvectors of T: admissibility residual and low/high decomposition
    ev, U = np.linalg.eigh(M)
    order = np.argsort(-np.abs(ev))
    res['vec_diag'] = []
    for r in range(4):
        v = U[:, order[r]]
        vl, rr, psi = adm_project(v, nt, dt, alpha, beta, xi)
        nv2 = float(np.vdot(v, v).real)
        # split admissible part into low/high via DFT of psi
        ak = vec_coeff(vl[:nt], nt); bk = vec_coeff(vl[nt:], nt)
        ea = np.exp(alpha * xi); eb = np.exp(beta * xi)
        psim = (ea * ak + eb * bk) / (ea ** 2 + eb ** 2)
        lowmask = np.abs(xi) < X0
        psiL = np.where(lowmask, psim, 0)
        psiH = np.where(~lowmask, psim, 0)
        vL = np.concatenate([psiL * ea, psiL * eb]); vH = np.concatenate([psiH * ea, psiH * eb])
        quad = lambda x, y: float(np.vdot(x, M @ y).real)
        # note: dt weights cancel in ratios
        item = dict(k=r, eig=float(ev[order[r]]),
                    frac_adm=float(np.vdot(vl, vl).real / nv2),
                    frac_res=float(np.vdot(rr, rr).real / nv2),
                    frac_low=float(np.vdot(vL, vL).real / nv2),
                    frac_high=float(np.vdot(vH, vH).real / nv2),
                    q_LL=quad(vL, vL), q_HH=quad(vH, vH), q_LH=2 * quad(vL, vH),
                    q_res=2 * quad(rr, vl) + quad(rr, rr),
                    qsum_P=float(np.vdot(v, parts['P'] @ v).real) if 'P' in parts else None,
                    qsum_D=float(np.vdot(v, -parts['-D'] @ v).real) if '-D' in parts else None,
                    qsum_K=float(np.vdot(v, -parts['-K'] @ v).real) if '-K' in parts else None)
        # direction test on the high part: P vs -(D+K)
        if vH is not None and np.vdot(vH, vH).real > 1e-12 and 'P' in parts:
            u = vH / math.sqrt(float(np.vdot(vH, vH).real))
            Pu = parts['P'] @ u; DKu = parts['-(D+K)'] @ u
            item['uH'] = dict(P_quad=float(np.vdot(u, Pu).real),
                              DK_quad=float(np.vdot(u, DKu).real),
                              T_quad=float(np.vdot(u, M @ u).real),
                              P_norm=float(np.linalg.norm(Pu) / np.linalg.norm(u)),
                              DK_norm=float(np.linalg.norm(DKu) / np.linalg.norm(u)))
        res['vec_diag'].append(item)
        print(f'vec k={r} eig={item["eig"]:+.5f} adm={item["frac_adm"]:.4f} res={item["frac_res"]:.2e} '
              f'low={item["frac_low"]:.3f} high={item["frac_high"]:.3f} qLL={item["q_LL"]:+.4f} '
              f'qHH={item["q_HH"]:+.4f} qLH={item["q_LH"]:+.4f} qres={item["q_res"]:+.2e}'
              + (f' | uH: P={item["uH"]["P_quad"]:+.4f} DK={item["uH"]["DK_quad"]:+.4f} T={item["uH"]["T_quad"]:+.4f} '
                 f'Pn={item["uH"]["P_norm"]:.4f} DKn={item["uH"]["DK_norm"]:.4f}' if 'uH' in item else ''),
              flush=True)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', tag.replace('split_', 'band2_') + '.json')
    json.dump(res, open(out, 'w'), indent=1)
    print('saved', out, flush=True)


if __name__ == '__main__':
    main()
