"""r/b/fine_scan.py -- fine tau-grid 2D scan of B_N(s,z) at the empirically optimal sigma_s=sigma_z
= alpha + shift, for each N.  Also reports the diagonal-vs-off-diagonal comparison."""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import lib_ptval as L
import scan2d as S

if __name__ == '__main__':
    shift = float(sys.argv[1]) if len(sys.argv) > 1 else 0.025
    nt = int(sys.argv[2]) if len(sys.argv) > 2 else 41
    tmax = float(sys.argv[3]) if len(sys.argv) > 3 else 2.0
    cases = [(194,0.04),(262,0.04),(382,0.04),(1594,0.04),(194,0.06),(262,0.06),(382,0.06),(1594,0.06)]
    rows = []
    for N, al in cases:
        sg = al + shift
        out, B, taus = S.scan(N, al, nt=nt, tmax=tmax, sig_s=sg, sig_z=sg, verbose=False)
        b = out['best']; d = out['diag_best']; o = out['best_off05']
        rows.append(dict(N=N, alpha=al, sigma=sg, delta_R=out['delta_R'], fac=out['fac4D'],
                         tau_s=b['tau_s'], tau_z=b['tau_z'], absE=b['absE'], B=b['B'], ratio=b['ratio'],
                         B_diag=d['B'], ratio_diag=d['ratio'], tau_diag=d['tau'],
                         B_off=o['B'], ratio_off=o['ratio'], ts_off=o['tau_s'], tz_off=o['tau_z'],
                         normT=None))
        np.save(os.path.join(ROOT, 'r', 'b', f'fineB_N{N}_a{al:g}.npy'), B)
        print(f"N={N:5d} a={al:.2f} sigma={sg:.4f} |E|max={b['absE']:.3f} B={b['B']:.4f} "
              f"B/dR={b['ratio']:.3f} | diag B={d['B']:.4f} ({d['ratio']:.3f}) | off B={o['B']:.4f} ({o['ratio']:.3f})"
              f" at (ts={b['tau_s']:+.2f},tz={b['tau_z']:+.2f})", flush=True)
    json.dump(rows, open(os.path.join(ROOT, 'r', 'b', f'fine_scan_shift{shift:g}.json'), 'w'), indent=1)
    print()
    print(f"{'N':>6} {'alpha':>6} {'delta_R':>8} {'sup|E|':>8} {'B_max':>8} {'B/dR':>7} {'B_diag':>8} {'B_off':>8}")
    for r in rows:
        print(f"{r['N']:>6} {r['alpha']:>6.2f} {r['delta_R']:>8.4f} {r['absE']:>8.3f} {r['B']:>8.4f} {r['ratio']:>7.3f} {r['B_diag']:>8.4f} {r['B_off']:>8.4f}")
