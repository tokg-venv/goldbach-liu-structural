"""Convergence of the D and K parts of <T_N v,v> in the truncation height T (dt fixed 0.02)."""
import sys, os, time, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import toperator as O
from riesz import c_phi, G_arith, sigma_ser
N=194; kind="sin4"; tgt=c_phi(kind)*sigma_ser(N)-G_arith(N,kind)
print("target:", tgt, flush=True)
for T in (10.0, 15.0, 20.0, 30.0):
    Nt = int(round(2*T/0.02))+1
    t0=time.time()
    r = O.quad_form(N=N, alpha=0.06, beta=0.125, kind=kind, T=T, Nt=Nt, parts=("D","K"), verbose=False)
    print(f"T={T:5.1f} Nt={Nt:5d}  D={r.get('D',0):+.8f} K={r.get('K',0):+.8f}  D+K={r.get('D',0)+r.get('K',0):+.8f} [{time.time()-t0:.0f}s]", flush=True)
