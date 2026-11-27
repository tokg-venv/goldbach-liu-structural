
import numpy as np, math
from model import PRo, logP_N, P_N
N=194
for w in [0.08, 0.12, 0.16, 0.25]:
    a = logP_N(w, N, 3_000_000.0)
    for X in [3e4, 1e5, 3e5]:
        b = logP_N(w, N, X)
        print(f"w={w} X={X:.0e}: logP err = {b-a:+.3e}   rel P err = {abs(math.exp(b-a)-1):.2e}")
