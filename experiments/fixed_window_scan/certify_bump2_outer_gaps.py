#!/usr/bin/env python3
"""Bound the fixed-output Hardy row on gaps between up to 64 shifts."""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

from flint import arb, ctx
import numpy as np

from bump2_prime_pairs import segment_prime_bases, sieve
import certify_bump2_reverse_triangle as cert
from certify_bump2_joined_branches import emit_bounds


MODEL_PANELS = 512
LAST_SHIFT = 64
BANDS = ((50, 820), (820, 1620), (1620, 3220), (3220, 6420))  # endpoints in hundredths


def model_series_ratio(k, base_primes):
    ratio = arb(1)
    for p in base_primes:
        p = int(p)
        if p > k:
            break
        if k % p == 0 and cert.BASE % p != 0:
            ratio *= arb(p - 1) / (p - 2)
    return ratio


def model_mass(k, base_primes):
    """Get the normalized model mass, with plus minus minus combined."""
    length = arb(9)/1000
    step = length/MODEL_PANELS
    total = arb(0)
    for i in range(MODEL_PANELS):
        t = arb(2*i + 1)/(2*MODEL_PANELS)
        x = arb(1)/1000 + length*t
        root_difference = 2*x/((k+x).sqrt() + (k-x).sqrt())
        total += cert.bump(t)*root_difference
    total *= step
    # The second t derivative of the combined integrand is bounded by 6.
    error = length*6/(24*MODEL_PANELS**2)
    return model_series_ratio(k, base_primes) * ((total - error).union(total + error))


def branch_mass(N, k, side, left, right, m, weights, base_primes, cells=None):
    start, end = sorted((k*N + side*left, k*N + side*right))
    bases = segment_prime_bases(start, end, base_primes)
    partners = k*N + side*m
    bases = bases[partners - start]
    masses = ((i, weights[i]*arb(int(bases[i])).log() * (arb(int(partners[i]))/N).sqrt())
              for i in np.flatnonzero(bases))
    if cells is None:
        return sum((mass for _, mass in masses), arb(0)), None
    cell_indices, count = cells
    bins = [arb(0) for _ in range(count)]
    for i, mass in masses:
        bins[cell_indices[i]] += mass
    return sum(bins, arb(0)), bins


def prefix_masses(N, base_primes, series, model, *, branch_profiles=None):
    left, right = N//1000 + 1, (N-1)//100
    bases = segment_prime_bases(left, right, base_primes)
    m = np.arange(left, right + 1, dtype=np.int64)
    mask = (bases != 0) & (np.gcd(m, N) == 1)
    m, bases = m[mask], bases[mask]
    weights = [cert.log_prime(int(base)) * cert.bump(arb(1000*int(n)-N)/(9*N))/(N*series)
               for n, base in zip(m, bases, strict=True)]
    if branch_profiles is not None:
        first, count, profiles = branch_profiles
        # All m are strictly between the bump endpoints. Integer positions
        # on a cell boundary are assigned to the cell on the right.
        cell_indices = np.fromiter((((1000*int(n) - N)*count)//(9*N) for n in m),
                                   dtype=np.intp, count=len(m))
    full, fresh = [arb(0)], [arb(0)]
    for k, model_k in enumerate(model, start=1):
        cells = (cell_indices, count) if branch_profiles is not None and k >= first else None
        (plus, plus_bins), (minus, minus_bins) = (
            branch_mass(N, k, s, left, right, m, weights, base_primes, cells) for s in (1, -1)
        )
        if cells is not None:
            profiles[k] = (plus_bins, minus_bins)
        mass = plus - minus - model_k
        full.append(full[-1] + mass)
        fresh.append(fresh[-1] + mass if k > 8 else arb(0))
    # Independent interval propagation avoids subtracting the uncertainty in
    # the first eight shifts from itself when calculating the fresh component.
    return full, fresh


def gap_weights(weight_tail, left, right):
    for k in range(1, LAST_SHIFT + 1):
        lo, hi = max(left, 100*k + 1), min(right, 100*k + 99)
        if lo < hi:
            yield k, weight_tail(arb(lo)/100) - weight_tail(arb(hi)/100)


def evaluate(j, base_primes, series, model):
    N = cert.BASE * 2**j
    alpha, beta = 1/arb(N).log(), arb(1)/8
    weight_tail = cert.inverse_weight_tail(N, alpha, beta)
    scale = (2*arb.pi()/cert.output_norm_sq(N, alpha, beta)).sqrt()
    full, fresh = prefix_masses(N, base_primes, series, model)

    interior = list(gap_weights(weight_tail, 101, 799))
    center = sum(full[k]*weight for k, weight in interior)/sum(weight for _, weight in interior)
    centered = scale * sum(weight*(full[k] - center)**2 for k, weight in interior).nonnegative_part().sqrt()
    incoming = full[8]
    rows = []
    for left, right in BANDS:
        weights = list(gap_weights(weight_tail, left, right))
        total = sum(weight*full[k]**2 for k, weight in weights)
        row = dict(j=j, N=N, left=left/100, right=right/100)
        if left == BANDS[0][0]:
            emit_bounds(row, "q_centered_interior_check", centered)
        else:
            base = incoming**2 * sum(weight for _, weight in weights)
            added = sum(weight*fresh[k]**2 for k, weight in weights)
            cross = 2 * incoming * sum(weight*fresh[k] for k, weight in weights)
            total = total.intersection(base + added + cross)
            emit_bounds(row, "q_incoming", scale*base.nonnegative_part().sqrt())
            emit_bounds(row, "q_fresh", scale*added.nonnegative_part().sqrt())
            emit_bounds(row, "cross_squared_score", scale**2*cross)
            emit_bounds(row, "prefix_after_8", incoming)
        emit_bounds(row, "q_gap", scale*total.nonnegative_part().sqrt())
        rows.append(row)
    cert.log_prime.cache_clear()
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--j", type=int, nargs="+", default=list(range(16)))
    parser.add_argument("--output", type=Path, default=cert.DATA / "bump2_outer_gaps.csv")
    args = parser.parse_args()
    if min(args.j) < 0:
        parser.error("--j must be nonnegative")
    ctx.prec = 128
    cert.DIGITS = 16
    max_n = cert.BASE * 2**max(args.j)
    prime, _ = sieve(max(math.isqrt((LAST_SHIFT + 1)*max_n), cert.PRIME_CUTOFF))
    base_primes = np.flatnonzero(prime)
    series = cert.singular_series(prime)
    models = [model_mass(k, base_primes) for k in range(1, LAST_SHIFT + 1)]
    rows = []
    for j in args.j:
        result = evaluate(j, base_primes, series, models)
        rows.extend(result)
        scores = " ".join(f"[{row['q_gap_lo']},{row['q_gap_hi']}]" for row in result)
        print(f"j={j} {scores}", flush=True)
    fields = list(dict.fromkeys(key for row in rows for key in row))
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
