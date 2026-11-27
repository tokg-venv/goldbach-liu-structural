"""h2/b/dyadic/marginal.py -- where in the t-square the residual HS mass sits, per dyadic lag band.

Lag on integer grid k=|i-j|; bands as in profile.py.
For each band: share of I_E mass with both |t|<=T/2 (interior), max|t|<=T/4, any |t|>T/2 (boundary),
and mass-weighted mean of max(|t_i|,|t_j|).
"""
import numpy as np, math, os, json, sys

KEDGES = [0, 1, 2, 4, 8, 16, 32, 64, 128, 10**9]


def load(tag):
    ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    return np.load(os.path.join(ROOT, 'h2', 'b', 'data', tag + '.npz'))


def main():
    tag = sys.argv[1]
    d = load(tag)
    s = d['s']; dt = float(d['dt']); nt = len(s) // 2; ts = d['ts']; T = float(ts[-1])
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    E = d['M'] * den / dt
    wE = dt * dt / np.abs(den) ** 2 * np.abs(E) ** 2
    Kmat = np.abs(np.subtract.outer(np.arange(nt), np.arange(nt)))
    TT = np.tile(ts, 2)
    maxabs = np.maximum(np.abs(TT[:, None]), np.abs(TT[None, :]))
    IE = float(wE.sum())
    out = dict(tag=tag, T=T, nt=nt, IE=IE, rows=[])
    print(f'=== {tag}: T={T} nt={nt} IE={IE:.6f}', flush=True)
    print(' band |Δt|       share    interior  max|t|<=T/4  boundary    <max|t|>', flush=True)
    chk = 0.0
    for j in range(len(KEDGES) - 1):
        lo, hi = KEDGES[j], KEDGES[j + 1]
        m = (Kmat >= lo) & (Kmat < hi)
        M = np.tile(m, (2, 2))
        w = np.where(M, wE, 0.0)
        tot = float(w.sum()); chk += tot
        interior = float(w[maxabs <= T / 2].sum()) / tot if tot else 0
        int4 = float(w[maxabs <= T / 4].sum()) / tot if tot else 0
        boundary = float(w[maxabs > T / 2].sum()) / tot if tot else 0
        mabs = float((w * maxabs).sum() / tot) if tot else 0.0
        lab = f'[{lo*dt:g},{hi*dt:g})' if hi < 10**9 else f'[{lo*dt:g},inf)'
        out['rows'].append(dict(band=lab, IE=tot, fIE=tot / IE, interior=interior, int4=int4, boundary=boundary, meanmax=mabs))
        print(f'{lab:>14s} {tot/IE:8.4f}  {interior:8.4f}   {int4:9.4f}   {boundary:8.4f}   {mabs:8.2f}', flush=True)
    print('coverage %.8f' % (chk / IE), flush=True)
    op = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', tag.replace('split_', 'marg_') + '.json')
    json.dump(out, open(op, 'w'), indent=1)
    print('saved', op, flush=True)


if __name__ == '__main__':
    main()
