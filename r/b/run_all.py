"""r/b/run_all.py -- N-scaling of the point-value lower bound at fixed strip (alpha,beta)."""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path: sys.path.insert(0, d)
import scan_sigma as S

if __name__ == '__main__':
    cases = [(194,0.04),(194,0.06),(262,0.06),(382,0.06),(1594,0.06),(382,0.04),(1594,0.04)]
    if len(sys.argv) > 1:
        cases = [tuple(map(float, a.split(','))) for a in sys.argv[1:]]
        cases = [(int(a), b) for a, b in cases]
    summary = []
    for N, al in cases:
        out = S.scan3(int(N), float(al), nt=41, tmax=5.0)
        tag = f"N{int(N)}_a{al:g}"
        json.dump(out, open(os.path.join(ROOT, 'r', 'b', f'scan3_{tag}.json'), 'w'), indent=1)
        gb, go, gd = out['global_best'], out['global_off'], out['global_diag']
        summary.append(dict(N=int(N), alpha=float(al), delta_R=out['delta_R'],
                            sig_best=gb['sigma'], ts=gb['best']['ts'], tz=gb['best']['tz'],
                            absE=gb['best']['absE'], B=gb['best']['B'], ratio=gb['best']['ratio'],
                            B_best=gb['best']['B'],
                            B_off=go['off']['B'], ratio_off=go['off']['ratio'],
                            sig_off=go['sigma'], ts_off=go['off']['ts'], tz_off=go['off']['tz'],
                            B_diag=gd['diag']['B'], ratio_diag=gd['diag']['ratio']))
        print('-' * 100, flush=True)
    print()
    print('=' * 110)
    print(' SUMMARY: point-value lower bound vs (R) threshold delta_R = sqrt(S(N)/N)(log N)^{3/2}')
    print('=' * 110)
    print(f"{'N':>6} {'alpha':>6} {'delta_R':>8} {'sig*':>6} {'tau_s':>7} {'tau_z':>7} {'sup|E|':>8} {'B_max':>8} {'B/dR':>7} {'B_off':>8} {'off/dR':>7} {'B_diag':>8}")
    for r in summary:
        print(f"{r['N']:>6} {r['alpha']:>6.3f} {r['delta_R']:>8.4f} {r['sig_best']:>6.3f} {r['ts']:>+7.2f} {r['tz']:>+7.2f}"
              f" {r['absE']:>8.3f} {r['B']:>8.4f} {r['ratio']:>7.3f} {r['B_off']:>8.4f} {r['ratio_off']:>7.3f} {r['B_diag']:>8.4f}", flush=True)
    json.dump(summary, open(os.path.join(ROOT, 'r', 'b', 'summary_scaling.json'), 'w'), indent=1)
