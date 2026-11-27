"""routea/scan_alpha.py -- convergence + alpha-independence scan of <T_N v_N, v_N>.
Exact value must equal c_phi*S(N)-G(N), independent of the strip parameter alpha.
"""
import sys, os, time, json, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import toperator as O
from riesz import c_phi, G_arith, sigma_ser, Q_N

N = 194; kind = "sin4"
target = c_phi(kind)*sigma_ser(N) - G_arith(N, kind)
print(f"TARGET  c_phi*S(N)-G(N) = {target:.12f}   (N={N}, phi={kind})", flush=True)
rows = []
combos = [(0.06, 8.0, 401), (0.06, 10.0, 1001), (0.06, 10.0, 2001),
          (0.06, 14.0, 1401), (0.04, 10.0, 2001), (0.08, 10.0, 1001)]
for alpha, T, Nt in combos:
    t0 = time.time()
    r = O.quad_form(N=N, alpha=alpha, beta=0.125, kind=kind, T=T, Nt=Nt, verbose=False)
    tot = sum(r.values())
    rows.append(dict(alpha=alpha, T=T, Nt=Nt, dt=2*T/(Nt-1), P=r.get("P",0.0), D=r.get("D",0.0),
                     K=r.get("K",0.0), total=tot, QN=Q_N(N, alpha, 0.125, kind),
                     rel=(tot-target)/target, sec=time.time()-t0))
    print(f"alpha={alpha:.3f} T={T:4.1f} Nt={Nt:5d} dt={2*T/(Nt-1):.4f} | P={r.get('P',0):+.8f} "
          f"D={r.get('D',0):+.8f} K={r.get('K',0):+.8f} | total={tot:+.10f} "
          f"target={target:+.10f} rel={(tot-target)/target:+.3e} QN={rows[-1]['QN']:.5f} [{time.time()-t0:.0f}s]", flush=True)
json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"scan_alpha.json"),"w"), indent=1)
print("done", flush=True)
