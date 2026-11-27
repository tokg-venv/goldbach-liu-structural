"""h2/b/band.py -- frequency-band compression norms of T_N and its exact parts.

Discretisation (paper convention): s = [alpha+i t ; beta+i t], t = -T..T step dt (n=2*nt),
inner product <x,y> = dt * sum_i conj(x_i) y_i, operator matrix M with ||M|| = max|eig|.

Frequency: per line FFT.  'naive' subspace = vectors whose two lines' DFT vanish outside the
band (2 lines independent);  'adm' subspace = H^2-admissible band-limited functions
h(s) = int psi(xi) e^{s xi} dxi, one complex vector per frequency bin:
    b_k = (e^{alpha xi_k} e^{i xi_k t}, e^{beta xi_k} e^{i xi_k t}) / ||.||_{dt}.
For each operator X the compression norm is max|eig| of B^H X B (Hermitian).
"""
import numpy as np, math, os, json, sys

dt_of = lambda T, nt: 2.0 * T / (nt - 1)

def load(tag):
    ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    return np.load(os.path.join(ROOT, 'h2', 'b', 'data', tag + '.npz'))

def freq_masks(nt, dt):
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    return xi

def dft_proj_matrix(nt, dt, maskfun):
    """Projection P (nt x nt) acting on a line: P = F^H diag(m) F with F the (non-normalised) DFT / nt.
    Orthogonal for the uniform dt-weighted inner product."""
    F = np.fft.fft(np.eye(nt), axis=0)          # F[j,k] = sum_j exp(-2pi i jk/nt)
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    m = maskfun(xi).astype(float)
    P = (F.conj().T * m[None, :]) @ F / nt**2
    return P, xi

def adm_basis(nt, dt, alpha, beta, maskfun):
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    idx = np.where(maskfun(xi))[0]
    t = dt * np.arange(nt) - (dt * (nt - 1) / 2.0)
    cols = []
    for k in idx:
        x = xi[k]
        b = np.concatenate([math.exp(alpha * x) * np.exp(1j * x * t),
                            math.exp(beta * x) * np.exp(1j * x * t)])
        nrm = math.sqrt(dt * float(np.vdot(b, b).real))
        cols.append(b / nrm)
    return np.array(cols).T, idx

def comp_norm_adm(X, B):
    A = B.conj().T @ X @ B
    A = 0.5 * (A + A.conj().T)
    ev = np.linalg.eigvalsh(A)
    return float(np.abs(ev).max()), ev

def comp_norm_naive(X, P):
    Y = P @ X @ P
    Y = 0.5 * (Y + Y.conj().T)
    return float(np.abs(np.linalg.eigvalsh(Y)).max())

def energy_frac(v, nt, xi, lo, hi):
    a = np.fft.fft(v[:nt]); b = np.fft.fft(v[nt:])
    E = np.abs(a) ** 2 + np.abs(b) ** 2
    m = (np.abs(xi) >= lo) & (np.abs(xi) < hi)
    return float(E[m].sum() / E.sum())

def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else 'split_N2986_T10_dt0.1'
    d = load(tag)
    N = int(d['N']); alpha = float(d['alpha']); beta = float(d['beta'])
    M = d['M']; s = d['s']; dt = float(d['dt']); n = len(s); nt = n // 2
    X0 = math.log(N / 2.0); X1 = math.log(N)
    xi = freq_masks(nt, dt)
    print(f'=== {tag}: N={N} alpha={alpha:.6f} beta={beta} dt={dt} n={n} nt={nt} dxi={xi[1]:.4f}', flush=True)
    ops = {'T': M}
    for key, nm in (('MP', 'P'), ('MD', '-D'), ('MK', '-K')):
        if key in d.files:
            ops[nm] = d[key]
    if 'MD' in ops and 'MK' in ops:
        ops['-(D+K)'] = ops['-D'] + ops['-K']
    ev = np.linalg.eigvalsh(M)
    order = np.argsort(-np.abs(ev))
    U = np.linalg.eigh(M)[1]
    # eigenvectors of each part (for the eigenvector-frequency story)
    res = {'tag': tag, 'N': N, 'alpha': alpha, 'beta': beta, 'dt': dt, 'nt': nt,
           'xi_grid': float(xi[1]), 'logN2': X0, 'logN': X1, 'ops_full_norm': {}, 'bands': {},
           'eig_T_top': [float(ev[i]) for i in order[:10]],
           'vec_energy_T': [], 'vec_energy_P': []}
    for nm, X in ops.items():
        res['ops_full_norm'][nm] = float(np.abs(np.linalg.eigvalsh(X)).max())
    # top eigenvector frequency content
    for r in range(6):
        v = U[:, order[r]]
        res['vec_energy_T'].append(dict(k=r, eig=float(ev[order[r]]),
            below=energy_frac(v, nt, xi, 0, X0), core=energy_frac(v, nt, xi, X0, X0 + 2),
            above=energy_frac(v, nt, xi, X0, 1e9), mean_abs_xi=float((np.abs(xi) * (np.abs(np.fft.fft(v[:nt]))**2 + np.abs(np.fft.fft(v[nt:]))**2)).sum() /
                (np.abs(np.fft.fft(v[:nt]))**2 + np.abs(np.fft.fft(v[nt:]))**2).sum())))
    if 'P' in ops:
        evP, UP = np.linalg.eigh(ops['P'])
        oP = np.argsort(-np.abs(evP))
        for r in range(4):
            v = UP[:, oP[r]]
            res['vec_energy_P'].append(dict(k=r, eig=float(evP[oP[r]]),
                below=energy_frac(v, nt, xi, 0, X0), core=energy_frac(v, nt, xi, X0, X0 + 2),
                above=energy_frac(v, nt, xi, X0, 1e9)))
    # band definitions
    bands = {
        'low[0,X0)': (lambda x: (np.abs(x) < X0)),
        'core[X0,X0+2]': (lambda x: (np.abs(x) >= X0) & (np.abs(x) <= X0 + 2)),
        'mid[X0+2,X0+6]': (lambda x: (np.abs(x) > X0 + 2) & (np.abs(x) <= X0 + 6)),
        'high[X0,inf)': (lambda x: (np.abs(x) >= X0)),
        'all': (lambda x: np.ones_like(x, bool)),
        'peak[logN-.5,logN+.5]': (lambda x: (np.abs(x) >= X1 - 0.5) & (np.abs(x) <= X1 + 0.5)),
        'core4[X0,X0+4]': (lambda x: (np.abs(x) >= X0) & (np.abs(x) <= X0 + 4)),
    }
    for bname, mf in bands.items():
        P, _ = dft_proj_matrix(nt, dt, mf)
        big = np.zeros((n, n), dtype=np.complex128)
        big[:nt, :nt] = P; big[nt:, nt:] = P
        B, idx = adm_basis(nt, dt, alpha, beta, mf)
        row = {'n_modes': int(len(idx))}
        for nm, X in ops.items():
            row['naive_' + nm] = comp_norm_naive(X, big)
            row['adm_' + nm] = comp_norm_adm(X, B)[0]
        res['bands'][bname] = row
        print(bname, 'modes', len(idx), {k: (round(v, 5) if isinstance(v, float) else v) for k, v in row.items()}, flush=True)
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data',
                                     tag.replace('split_', 'band_') + '.json'), 'w'), indent=1)
    print(json.dumps({k: res[k] for k in ('ops_full_norm', 'eig_T_top')}, indent=1), flush=True)
    print('T top vec energy:', json.dumps(res['vec_energy_T'][:3], indent=1), flush=True)
    print('P top vec energy:', json.dumps(res['vec_energy_P'][:3], indent=1), flush=True)

if __name__ == '__main__':
    main()
