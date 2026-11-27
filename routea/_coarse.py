import sys, os, time, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import toperator as O
from riesz import c_phi, G_arith, sigma_ser
N=194; kind="sin4"
target = c_phi(kind)*sigma_ser(N) - G_arith(N,kind)
print("target c_phi*S(N)-G(N) =", target)
t0=time.time()
r = O.quad_form(N=N, alpha=0.06, beta=0.125, kind=kind, T=8.0, Nt=401)
print("coarse result:", r, " total=", sum(r.values()), " time %.1fs"%(time.time()-t0))
