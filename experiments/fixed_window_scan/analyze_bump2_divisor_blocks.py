#!/usr/bin/env python3
"""Split the signed double Möbius remainder by ab, shift and branch."""
import argparse
from bisect import bisect_right
import csv
import math
from pathlib import Path

import numpy as np

from analyze_bump2_divisors import (
    BASE, DATA, SERIES_CUTOFF, lambda_interval, mobius_values,
    singular_series_midpoint, truncated_interval,
)
from bump2_prime_pairs import sieve


def large_ab_terms(n, k, side, left, right, cutoff, mu, weight):
    # For ell=m/a and r=(k*n+side*m)/b, ab>n iff ell*r<m*(k*n+side*m)/n.
    max_product = (right*(k*n + side*right) - 1)//n
    max_divisor = max_product//(cutoff + 1)
    divisors = [d for d in range(cutoff + 1, max_divisor + 1)
                if mu[d] and math.gcd(d, BASE) == 1]
    log_weight = {d: int(mu[d])*math.log(d/cutoff) for d in divisors}

    for ell in divisors:
        end = bisect_right(divisors, max_product//ell)
        for r in divisors[:end]:
            if math.gcd(ell, r) != 1:
                continue
            # m is a multiple of ell and m == -side*k*n (mod r).
            period = ell*r
            residue = ell*((-side*k*n*pow(ell, -1, r)) % r)
            first = left + (residue - left) % period
            for m in range(first, right + 1, period):
                if m*(k*n + side*m) > n*period and math.gcd(m, BASE) == 1:
                    yield float(weight[m - left])*log_weight[ell]*log_weight[r]


def branch_blocks(n, prime, powers, series, reference):
    cutoff = int(n**0.4)
    if not cutoff**5 <= n**2 < (cutoff + 1)**5:
        raise ArithmeticError(f"N={n}: incorrect divisor cutoff")
    left, right = n//1000 + 1, (n - 1)//100
    m = np.arange(left, right + 1)
    x = m/n
    t = (1000*m - n)/(9*n)
    bump = np.exp(4 - 1/(t*(1 - t))) * (np.gcd(m, BASE) == 1)
    divisor_limit = (right*(5*n + right) - 1)//(n*(cutoff + 1))
    mu = mobius_values(max(cutoff, divisor_limit), prime)
    coefficients = np.zeros(cutoff + 1)
    coefficients[1:] = mu[1:cutoff + 1]*np.log(cutoff/np.arange(1, cutoff + 1))
    first = (lambda_interval(left, right, prime, powers)
             - truncated_interval(left, right, coefficients))

    rows = []
    for k in range(2, 6):
        weight = bump*(np.sqrt(k + x) + np.sqrt(k - x))/(2*n*series)
        for side in (1, -1):
            lo, hi = sorted((k*n + side*left, k*n + side*right))
            second = (lambda_interval(lo, hi, prime, powers)
                      - truncated_interval(lo, hi, coefficients))
            # Report raw branch values before multiplying by the outer side sign.
            full = float((weight*first) @ second[::side])
            terms = list(large_ab_terms(n, k, side, left, right, cutoff, mu, weight))
            large = math.fsum(terms)
            rows.append((k, side, full - large, large, full, len(terms), math.fsum(map(abs, terms))))
    reconstructed = math.fsum(side*full for _, side, _, _, full, _, _ in rows)
    if abs(reconstructed - reference) > 1e-13:
        raise ArithmeticError(f"N={n}: branch split disagrees with the archived double remainder")
    return cutoff, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exponents", nargs="+", type=int, choices=range(13), default=range(13))
    parser.add_argument("--output", type=Path, default=DATA / "bump2_divisor_blocks.csv")
    args = parser.parse_args()
    largest = BASE * 2**max(args.exponents)
    prime, powers = sieve(max(SERIES_CUTOFF, 5*largest + (largest - 1)//100))
    series = singular_series_midpoint(prime)
    with (DATA / "bump2_divisor_terms.csv").open(newline="") as source:
        references = {int(row["j"]): float(row["remainder_both"])
                      for row in csv.DictReader(source) if row["cutoff_exponent"] == "2/5"}
    with args.output.open("w", newline="") as destination:
        writer = csv.writer(destination, lineterminator="\n")
        writer.writerow(["j", "N", "R", "k", "side", "ab_le_N", "ab_gt_N", "full",
                         "ab_gt_N_terms", "ab_gt_N_absolute_mass"])
        for j in args.exponents:
            n = BASE * 2**j
            cutoff, rows = branch_blocks(n, prime, powers, series, references[j])
            for k, side, small, large, full, terms, mass in rows:
                writer.writerow([j, n, cutoff, k, side,
                                 *(format(value, ".13e") for value in (small, large, full)),
                                 terms, format(mass, ".13e")])
            small = math.fsum(side*small for _, side, small, _, _, _, _ in rows)
            large = math.fsum(side*large for _, side, _, large, _, _, _ in rows)
            print(f"j={j} ab<=N={small:+.8e} ab>N={large:+.8e} sum={references[j]:+.8e}", flush=True)


if __name__ == "__main__":
    main()
