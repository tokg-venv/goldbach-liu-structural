"""s/b/analyze.py -- aggregate all s/b/data/N*_A_*.json into tables (main + per-chi stats)."""
import json, glob, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DATA = os.path.join(ROOT, 's', 'b', 'data')

rows = []
for f in sorted(glob.glob(os.path.join(DATA, 'N*_pA_*.json'))):
    d = json.load(open(f))
    rows.append((d['N'], d))
rows.sort(key=lambda x: x[0])
print(f"{'N':>7} {'alpha':>9} {'nch':>5} {'||T||':>8} {'rmin':>7} {'rmax':>7} {'rmean':>7} "
      f"{'qmax':>7} {'T/rms':>6} {'herm':>8} {'secs':>5}")
for N, d in rows:
    st = d['stats']
    print(f"{N:7d} {d['alpha']:9.6f} {d['nch']:5d} {d['normT']:8.4f} {st['rmin']:7.4f} {st['rmax']:7.4f} "
          f"{st['rmean']:7.4f} {st['qmax']:7.4f} {d['normT']/math.sqrt(max(1e-12,st['qmax'])):6.2f} "
          f"{d['herm']:8.1e} {d['secs']:5.0f}")
print()
for N, d in rows:
    r = np.array(d['ratios']); q = np.array(d['quad'])
    i = int(np.argmax(r))
    print(f"N={N}: top chi idx={i} ratio={r[i]:.4f} quad={q[i]:.4f} | "
          f"components ||Pa||={d['nPA'][i]:.3f} ||Da||={d['nDA'][i]:.3f} ||Ka||={d['nKA'][i]:.3f} "
          f"||a||={d['nA'][i]:.3f} | cos={q[i]*d['nA'][i]/(r[i]*d['nA'][i]+1e-30):.3f}  "
          f"(i.e. <Ta,a>/(||Ta|| ||a||))")
    # also worst
    j = int(np.argmin(r))
    print(f"        bottom chi idx={j} ratio={r[j]:.4f} quad={q[j]:.4f} | "
          f"||Pa||={d['nPA'][j]:.3f} ||Da||={d['nDA'][j]:.3f} ||Ka||={d['nKA'][j]:.3f}")
