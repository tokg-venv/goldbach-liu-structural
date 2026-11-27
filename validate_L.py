
"""Validate L(s,chi) = p^{-s} sum_a chi(a) zeta(s,a/p) against the Euler product at Re s = 2."""
import numpy as np, math
from hurwitz import hurwitz
from gram_probe import char_matrix

def primes_upto(n):
    sieve = np.ones(n+1, bool); sieve[:2] = False
    for i in range(2, int(n**0.5)+1):
        if sieve[i]: sieve[i*i::i] = False
    return np.nonzero(sieve)[0]

for p in [97, 199]:
    CHI, js = char_matrix(p)
    av = np.arange(1, p)/p
    P = primes_upto(300000)
    keep = P != p
    Pk = P[keep]
    for t in [0.0, 1.7, 5.0]:
        s = complex(2.0, t)
        Z = hurwitz(s, av)
        L = (p**(-s)) * (CHI @ Z)
        chip = CHI[:, (Pk % p) - 1]
        fac = 1.0/(1.0 - chip*(Pk.astype(float)**(-s))[None, :])
        Lp = np.exp(np.sum(np.log(fac), axis=1))
        errs = np.abs(L-Lp)/np.abs(L)
        print(f"p={p} t={t}: max rel diff = {errs.max():.2e}  median {np.median(errs):.2e}")
