"""h2/b/hexclose/scan.py -- b-geometry optimisation of the Hexagon/rw-a matrix-element bound.

Reuses h2/d/opt_g.py (exact variational sup over g for FIXED b): Q_max(b).
Varies b's support geometry (position/width) within the exact identity's conditions:
  b in C_c^inf(0, N/10),  supp f = supp b / N  disjoint from supp g = (a_g, b_g),  b_g < 19/10.
Reports Q_max(b)/delta_N, and whether any geometry can reach delta_N / 10.
"""
import sys, os, math, json, time
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'h2', 'd'))
import opt_g as OG

DELTA = {2986: 0.4761167579280757, 4006: 0.4338712564319299, 10006: 0.3211510224232691,
         22054: 0.2447358468106496, 30030: 0.4323102395875476}


def one(N, a_g, b_g, blo, bhi, Lam):
    M = 0.5 * (blo + bhi)
    return OG.q_opt(N, M, a_g if False else a_g, b_g, Lam, blo=blo, bhi=bhi) if False else \
        OG.q_opt(N, M, 1.0 / math.log(N), 0.125, a_g, b_g, Lam, blo=blo, bhi=bhi)


def main():
    Ns = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [30030]
    which = sys.argv[2] if len(sys.argv) > 2 else 'main'
    out = {}
    for N in Ns:
        alpha = 1.0 / math.log(N)
        Lam, _ = OG.sieve_Lambda(int(1.2 * N) + 10)
        gw = (0.1005, 1.8995)   # widest allowed g window (best case for Q)
        gn = (0.8, 1.2)         # Hexagon window
        top = N / 10.0
        if which == 'main':
            supports = [
                (N / 20.0, top, 'baseline [N/20,N/10]'),
                (N / 40.0, top, 'lo=N/40'),
                (N / 100.0, top, 'lo=N/100'),
                (N / 300.0, top, 'lo=N/300'),
                (30.0, top, 'lo=30 (wide)'),
                (3.0, top, 'lo=3 (widest)'),
                (top / 2, top, 'narrow high [N/20,N/10]'),
                (N / 20.0, N / 15.0, 'narrow [N/20,N/15]'),
                (N / 40.0, N / 20.0, 'narrow [N/40,N/20]'),
                (N / 100.0, N / 20.0, 'narrow [N/100,N/20]'),
            ]
        else:
            supports = [
                (N / 20.0, top, 'baseline'),
                (3.0, top, 'widest lo=3'),
                (N / 100.0, top, 'lo=N/100'),
                (N / 20.0, N / 15.0, 'narrow [N/20,N/15]'),
            ]
        rows = []
        print(f'=== N={N} alpha={alpha:.6f} delta_N={DELTA.get(N)} ===', flush=True)
        print(' b-support (m/N)              atoms   ||v_f||    Q_max(wide g)   Q/delta   note', flush=True)
        for (blo, bhi, note) in supports:
            t0 = time.time()
            r = OG.q_opt(N, 0.5 * (blo + bhi), alpha, 0.125, gw[0], gw[1], Lam, blo=blo, bhi=bhi)
            q = r['Q']
            rows.append(dict(blo=blo, bhi=bhi, bloN=blo / N, bhiN=bhi / N, atoms=r['natoms'], nf=r['nf'], Q=q, note=note))
            print(f' [{blo/N:.5f},{bhi/N:.5f}]  {r["natoms"]:6d}  {r["nf"]:8.4f}   {q:11.6f}   {q/DELTA.get(N,float("nan")):9.4f}   {note}', flush=True)
        # also check Hexagon g-window at the best support
        best = max(rows, key=lambda r: r['Q'])
        rn = OG.q_opt(N, 0.5 * (best['blo'] + best['bhi']), alpha, 0.125, gn[0], gn[1], Lam, blo=best['blo'], bhi=best['bhi'])
        print(f'  best support with Hexagon g-window: Q={rn["Q"]:.6f}  Q/delta={rn["Q"]/DELTA.get(N,float("nan")):.4f}', flush=True)
        out[N] = dict(rows=rows, best_Q=best['Q'], best_note=best['note'], best_Q_hexwin=rn['Q'], delta=DELTA.get(N))
        print(flush=True)
    op = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'scan_' + which + '.json')
    os.makedirs(os.path.dirname(op), exist_ok=True)
    json.dump(out, open(op, 'w'), indent=1)
    print('saved', op, flush=True)


if __name__ == '__main__':
    main()
