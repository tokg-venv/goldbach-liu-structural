"""h2/b/vecdiag.py -- frequency decomposition of the top eigenvectors of T_N on the admissible H^2 subspace.

For a 2-line vector v (n=2nt), Fourier coefficients a_k of the alpha-line and b_k of the beta-line
(v_j = sum_k c_k e^{i xi_k t_j}).  Least-squares admissible part: h(s)=sum_k psi_k e^{s xi_k};
admissibility error = ||v - vl||/||v||.
"""
import numpy as np, math, os, json, sys


def load(tag):
    ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    return np.load(os.path.join(ROOT, 'h2', 'b', 'data', tag + '.npz'))


def rec(c, nt):
    return np.fft.ifft(c * nt)


def adm_split(v, nt, alpha, beta, xi, X0):
    a = np.fft.fft(v[:nt]) / nt
    b = np.fft.fft(v[nt:]) / nt
    ea = np.exp(alpha * xi); eb = np.exp(beta * xi)
    psi = (ea * a + eb * b) / (ea ** 2 + eb ** 2)
    vl = np.concatenate([rec(psi * ea, nt), rec(psi * eb, nt)])
    r = v - vl
    w = np.abs(psi) ** 2 * (ea ** 2 + eb ** 2)
    low = np.abs(xi) < X0
    vL = np.concatenate([rec(np.where(low, psi, 0) * ea, nt), rec(np.where(low, psi, 0) * eb, nt)])
    vH = np.concatenate([rec(np.where(~low, psi, 0) * ea, nt), rec(np.where(~low, psi, 0) * eb, nt)])
    return dict(vl=vl, r=r, psi=psi, w=w, low=low, vL=vL, vH=vH,
                frac_adm=float(np.vdot(vl, vl).real / np.vdot(v, v).real),
                frac_res=float(np.vdot(r, r).real / np.vdot(v, v).real),
                frac_low=float(w[low].sum() / w.sum()),
                frac_high=float(w[~low].sum() / w.sum()))


def main():
    tag = sys.argv[1]
    d = load(tag)
    N = int(d['N']); alpha = float(d['alpha']); beta = float(d['beta'])
    s = d['s']; dt = float(d['dt']); n = len(s); nt = n // 2
    M = d['M']; X0 = math.log(N / 2.0)
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    parts = {'T': M}
    for key, nm in (('MP', 'P'), ('MD', 'D'), ('MK', 'K')):
        if key in d.files:
            parts[nm] = d[key] if nm == 'P' else -d[key]
    if 'D' in parts and 'K' in parts:
        parts['DK'] = parts['D'] + parts['K']
    ev, U = np.linalg.eigh(M)
    order = np.argsort(-np.abs(ev))
    out = dict(tag=tag, N=N, alpha=alpha, beta=beta, dt=dt, nt=nt, logN2=X0,
               full_norms={k: float(np.abs(np.linalg.eigvalsh(X)).max()) for k, X in parts.items()},
               vecs=[])
    print(f'=== {tag}: N={N} alpha={alpha:.6f} beta={beta} log(N/2)={X0:.4f}', flush=True)
    print('full norms', {k: round(v, 4) for k, v in out['full_norms'].items()}, flush=True)
    for r in range(6):
        v = U[:, order[r]]
        sp = adm_split(v, nt, alpha, beta, xi, X0)
        nv2 = float(np.vdot(v, v).real)
        q = lambda x, y: float(np.vdot(x, M @ y).real)
        item = dict(k=r, eig=float(ev[order[r]]), frac_adm=sp['frac_adm'], frac_res=sp['frac_res'],
                    frac_low=sp['frac_low'], frac_high=sp['frac_high'],
                    q_LL=q(sp['vL'], sp['vL']), q_HH=q(sp['vH'], sp['vH']),
                    q_LH=2 * q(sp['vL'], sp['vH']),
                    q_crossAdm=2 * q(sp['r'], sp['vl']), q_res=q(sp['r'], sp['r']))
        # component quadratic forms on the full eigenvector and on its high part
        u = sp['vH'] / math.sqrt(max(float(np.vdot(sp['vH'], sp['vH']).real), 1e-300))
        item['uH'] = {nm: float(np.vdot(u, X @ u).real) for nm, X in parts.items()}
        item['uH_norm'] = {nm: float(np.linalg.norm(X @ u)) for nm, X in parts.items()}
        item['v_full'] = {nm: float(np.vdot(v, X @ v).real / nv2) for nm, X in parts.items()}
        out['vecs'].append(item)
        print(f'vec k={r} eig={item["eig"]:+.5f} adm={item["frac_adm"]:.4f} res={item["frac_res"]:.2e} '
              f'low={item["frac_low"]:.3f} high={item["frac_high"]:.3f} | qLL={item["q_LL"]:+.4f} '
              f'qHH={item["q_HH"]:+.4f} qLH={item["q_LH"]:+.4f} cross={item["q_crossAdm"]:+.2e} qres={item["q_res"]:+.2e}', flush=True)
        print('    uH quads:', {k: round(vv, 4) for k, vv in item['uH'].items()},
              ' uH norms:', {k: round(vv, 4) for k, vv in item['uH_norm'].items()}, flush=True)
        print('    v  quads:', {k: round(vv, 4) for k, vv in item['v_full'].items()}, flush=True)
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', tag.replace('split_', 'vecdiag_') + '.json')
    json.dump(out, open(outp, 'w'), indent=1)
    print('saved', outp, flush=True)


if __name__ == '__main__':
    main()
