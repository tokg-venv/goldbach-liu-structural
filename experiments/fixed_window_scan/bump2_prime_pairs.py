"""Integer prime-pair enumeration for bump 2 and shifts 1 through 8."""
import math

import numpy as np

BRANCHES = tuple((k, side) for k in range(1, 9) for side in (1, -1))


def sieve(limit):
    """Enumerate primes and the base prime of every nonprime prime power."""
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    root = math.isqrt(limit)
    for p in range(2, root + 1):
        if prime[p]:
            prime[p*p::p] = False
    powers = {}
    for p in map(int, np.flatnonzero(prime[:root + 1])):
        power = p * p
        while power <= limit:
            powers[power] = p
            power *= p
    return prime, powers


def sieve_limit(N):
    return 8*N + (N - 1)//100


def prime_pairs(N, prime, powers, branches=BRANCHES):
    """Yield (shift, sign, m, n, prime base of m, prime base of n)."""
    left, right = N//1000 + 1, (N - 1)//100
    candidates = [int(i) + left for i in np.flatnonzero(prime[left:right + 1])]
    candidates.extend(m for m in powers if left <= m <= right)
    for m in candidates:
        if math.gcd(m, N) != 1:
            continue
        base = m if prime[m] else powers[m]
        for k, side in branches:
            n = k*N + side*m
            other_base = n if prime[n] else powers.get(n)
            if other_base is not None:
                yield k, side, m, n, base, other_base
