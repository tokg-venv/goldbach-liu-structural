"""r/b/alpha_sweep.py -- does a smaller alpha (bigger 4*Delta) improve B_max/delta_N?"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path: sys.path.insert(0, d)
import scan2d as S
rows = []
for alpha in [0.02, 0.03, 0.04]:
    for N in [194, 262, 382, 1594]:
        sg = alpha + 0.025
        out, B, taus = S.scan(N, alpha, nt=41, tmax=2.0, sig_s=sg, sig_z=sg, verbose=False)
        b = out['best']
        rows.append(dict(N=N, alpha=alpha, sigma=sg, delta_R=out['delta_R'], fac=out['fac4D'],
                         absE=b['absE'], B=b['B'], ratio=b['ratio'],
                         ts=b['tau_s'], tz=b['tau_z'], B_diag=out['diag_best']['B']))
        print(f"N={N:5d} alpha={alpha:.2f} sigma={sg:.3f} 4D={out['fac4D']:.3f} |E|={b['absE']:6.3f} "
              f"B={b['B']:.4f} B/dR={b['ratio']:.3f}  (ts={b['tau_s']:+.2f},tz={b['tau_z']:+.2f})", flush=True)
print()
print(f"{'alpha':>6} {'N':>6} {'delta_R':>8} {'sup|E|':>8} {'B_max':>8} {'B/dR':>7}")
for r in rows:
    print(f"{r['alpha']:>6.2f} {r['N']:>6} {r['delta_R']:>8.4f} {r['absE']:>8.3f} {r['B']:>8.4f} {r['ratio']:>7.3f}")
json.dump(rows, open(os.path.join(ROOT, 'r', 'b', 'alpha_sweep.json'), 'w'), indent=1)
