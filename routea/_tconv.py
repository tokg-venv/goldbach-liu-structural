"""T-convergence of the full quadratic form (dt=0.02, alpha=0.06, phi=sin4)."""
import sys, os, time, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import toperator as O
from riesz import c_phi, G_arith, sigma_ser
N=194; kind="sin4"; tgt=c_phi(kind)*sigma_ser(N)-G_arith(N,kind)
print("TARGET = %.10f"%tgt, flush=True)
for T in (10.0, 14.0, 20.0, 30.0):
    Nt = int(round(2*T/0.02))+1
    t0=time.time()
    r = O.quad_form(N=N, alpha=0.06, beta=0.125, kind=kind, T=T, Nt=Nt, verbose=False)
    tot=sum(r.values())
    print(f"T={T:5.1f} Nt={Nt:5d} dt=0.02 | P={r.get('P',0):+.7f} D={r.get('D',0):+.7f} K={r.get('K',0):+.7f} | tot={tot:+.8f} rel={(tot-tgt)/tgt:+.2e} [{time.time()-t0:.0f}s]", flush=True)
print("done", flush=True)
