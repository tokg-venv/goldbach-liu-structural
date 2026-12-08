#!/usr/bin/env python3
"""Measure the signed truncated-divisor terms of the fixed symmetric witness."""
import argparse
import csv
import math
from pathlib import Path

import numpy as np

from bump2_prime_pairs import sieve

BASE = 30030
DATA = Path(__file__).resolve().parent / "data"
SERIES_CUTOFF = 200000
LEVELS = ((1, 4), (2, 5))


def singular_series_midpoint(prime):
    p = np.flatnonzero(prime[3:SERIES_CUTOFF + 1]) + 3
    truncated = np.exp(np.log1p(-1.0 / (p - 1)**2).sum())
    factor = 2 * math.prod((p - 1) / (p - 2) for p in (3, 5, 7, 11, 13))
    return factor * truncated * (1 - 0.5 / (SERIES_CUTOFF - 1))


def lambda_interval(first, last, prime, powers):
    values = np.zeros(last - first + 1)
    offsets = np.flatnonzero(prime[first:last + 1])
    values[offsets] = np.log(first + offsets)
    for power, base in powers.items():
        if first <= power <= last:
            values[power - first] = math.log(base)
    return values


def mobius_values(limit, prime):
    mu = np.ones(limit + 1, dtype=np.int8)
    for p in map(int, np.flatnonzero(prime[:limit + 1])):
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
    return mu


def truncated_interval(first, last, coefficients):
    values = np.zeros(last - first + 1)
    for d in np.flatnonzero(coefficients):
        values[(-first) % d::d] += coefficients[d]
    return values


def signed_terms(n, prime, powers, series):
    left, right = n//1000 + 1, (n - 1)//100
    m = np.arange(left, right + 1)
    x = m/n
    t = (1000*m - n)/(9*n)
    bump = np.exp(4 - 1/(t*(1 - t))) * (np.gcd(m, BASE) == 1)
    first = lambda_interval(left, right, prime, powers)
    cutoffs = [int(n**(p/q)) for p, q in LEVELS]
    mu = mobius_values(max(cutoffs), prime)
    coefficients = []
    for cutoff, (p, q) in zip(cutoffs, LEVELS, strict=True):
        assert cutoff**q <= n**p < (cutoff + 1)**q
        c = np.zeros(cutoff + 1)
        c[1:] = mu[1:cutoff + 1]*np.log(cutoff/np.arange(1, cutoff + 1))
        coefficients.append(c)
    first_truncated = [truncated_interval(left, right, c) for c in coefficients]
    totals = np.zeros((len(cutoffs), 4))
    exact = 0.0
    for k in range(2, 6):
        positive = (k*n + left, k*n + right)
        negative = (k*n - right, k*n - left)
        difference = (lambda_interval(*positive, prime, powers)
                      - lambda_interval(*negative, prime, powers)[::-1])
        weight = bump*(np.sqrt(k + x) + np.sqrt(k - x))/(2*n*series)
        exact += (weight*first) @ difference
        for i, (truncated, c) in enumerate(zip(first_truncated, coefficients, strict=True)):
            truncated_diff = (truncated_interval(*positive, c)
                              - truncated_interval(*negative, c)[::-1])
            totals[i] += [(weight*truncated) @ difference,
                          (weight*first) @ truncated_diff,
                          (weight*truncated) @ truncated_diff,
                          (weight*(first - truncated)) @ (difference - truncated_diff)]
    return cutoffs, exact, totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last-exponent", type=int, choices=range(13), default=12)
    parser.add_argument("--output", type=Path, default=DATA / "bump2_divisor_terms.csv")
    args = parser.parse_args()
    largest = BASE * 2**args.last_exponent
    prime, powers = sieve(max(SERIES_CUTOFF, 5*largest + (largest - 1)//100))
    series = singular_series_midpoint(prime)
    with (DATA / "bump2_symmetric_witness.csv").open(newline="") as source:
        certificates = {int(row["j"]): row for row in csv.DictReader(source)}
    with args.output.open("w", newline="") as destination:
        writer = csv.writer(destination, lineterminator="\n")
        writer.writerow(["j", "N", "cutoff_exponent", "R", "full", "truncated_first",
                         "truncated_second", "truncated_both", "remainder_both"])
        for j in range(args.last_exponent + 1):
            n = BASE * 2**j
            cutoffs, exact, totals = signed_terms(n, prime, powers, series)
            row = certificates[j]
            if not float(row["signed_counts_lo"]) <= exact <= float(row["signed_counts_hi"]):
                raise ArithmeticError(f"j={j} is outside the archived signed-count interval")
            for (p, q), cutoff, terms in zip(LEVELS, cutoffs, totals, strict=True):
                first, second, both, remainder = terms
                if abs(first + second - both + remainder - exact) > 1e-13:
                    raise ArithmeticError(f"j={j}, R={cutoff}: divisor split failed")
                writer.writerow([j, n, f"{p}/{q}", cutoff,
                                 *(format(value, ".13e") for value in (exact, *terms))])
            print(f"j={j} full={exact:+.8e} two remainders={totals[:, -1]}", flush=True)


if __name__ == "__main__":
    main()
