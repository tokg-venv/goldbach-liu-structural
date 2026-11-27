import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import v_eval
N=194; a=0.06; b=0.125
for kind in ("sin4","bump"):
    print("===",kind)
    for T in (5.0,10.0,20.0,30.0,60.0):
        vals=[abs(v_eval(np.array([a+1j*T]),N,a,b,kind,n=n)[0]) for n in (300,600,1200,2400)]
        print(f"  T={T:5.1f} n=300,600,1200,2400: " + " ".join(f"{x:.6e}" for x in vals))
