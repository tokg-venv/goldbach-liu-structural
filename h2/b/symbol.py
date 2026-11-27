"""h2/b/symbol.py -- frequency-resolved symbol: quadratic form of one admissible Fourier mode.

For each DFT bin xi_k, b_k = (e^{alpha xi} e^{i xi t}, e^{beta xi} e^{i xi t}) / ||.||_euclid.
Print  <b_k, X b_k>  for X = P, -D, -K, -(D+K), T  as a function of |xi_k|.
This is the diagonal of the compressed operator; it shows where D and K cancel.
"""
import numpy as np, math, os, sys


def load(tag):
    ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    return np.load(os.path.join(ROOT, 'h2', 'b', 'data', tag + '.npz'))


def main():
    tag = sys.argv[1]
    d = load(tag)
    N = int(d['N']); alpha = float(d['alpha']); beta = float(d['beta'])
    s = d['s']; dt = float(d['dt']); n = len(s); nt = n // 2
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    t = dt * np.arange(nt)
    ops = {}
    for key, nm in (('MP', 'P'), ('MD', '-D'), ('MK', '-K')):
        if key in d.files:
            ops[nm] = d[key]
    if '-D' in ops and '-K' in ops:
        ops['-(D+K)'] = ops['-D'] + ops['-K']
    ops['T'] = d['M']
    # build all admissible modes, Euclidean-normalised
    cols = []
    for k in range(nt):
        x = float(xi[k])
        b = np.concatenate([math.exp(alpha * x) * np.exp(1j * x * t),
                            math.exp(beta * x) * np.exp(1j * x * t)])
        cols.append(b / np.linalg.norm(b))
    B = np.array(cols).T
    out = {'tag': tag, 'N': N, 'alpha': alpha, 'beta': beta, 'dt': dt, 'nt': nt,
           'logN2': math.log(N / 2), 'logN': math.log(N), 'rows': []}
    print(f'=== symbol {tag}: N={N} alpha={alpha:.6f} beta={beta} nt={nt}', flush=True)
    print('  |xi|      P        -D        -K      -(D+K)      T', flush=True)
    rows = []
    for k in range(nt):
        r = {'xi': float(abs(xi[k])), 'xi_signed': float(xi[k])}
        for nm, X in ops.items():
            r[nm] = float(np.vdot(B[:, k], X @ B[:, k]).real)
        out['rows'].append(r)
    for k in range(nt):
        r = out['rows'][k]
        if k <= 20 or (k % 8 == 0):
            print(f"  {r['xi']:6.2f}  {r['P']:8.3f}  {r['-D']:8.3f}  {r['-K']:8.3f}  {r['-(D+K)']:8.3f}  {r['T']:8.4f}", flush=True)
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', tag.replace('split_', 'symbol_') + '.json')
    import json
    json.dump(out, open(outp, 'w'), indent=0)
    print('saved', outp, flush=True)


if __name__ == '__main__':
    main()
