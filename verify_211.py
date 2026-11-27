
"""Decisive test of the paper's density-series identity (2.11):
      sum_{k>=1} S(kN)/k^w  ==  S(N) zeta(w) P_N(w)   ?
"""
import numpy as np, math
from model import PR, S_ser, P_N, zeta

def S(N):
    return S_ser(N)

def series(w, N, kmax=400000):
    return sum(S(k*N)/k**w for k in range(1, kmax+1))

if __name__ == "__main__":
    N = 194
    for w in [2.0]:
        lhs = series(w, N)
        rhs = S(N)*zeta(w)*P_N(w, N)
        f2 = (1-2**-w)
        fN = np.prod([1-p**-w for p in PR if p>2 and N % p == 0])
        print(f"w={w}: series={lhs:.10f}")
        print(f"     S(N)zeta(w)P_N(w)             = {rhs:.10f}")
        print(f"     ... x (1-2^-w)*prod_(p|N)(1-p^-w) = {rhs*f2*fN:.10f}   (correction factor {f2*fN:.6f})")
