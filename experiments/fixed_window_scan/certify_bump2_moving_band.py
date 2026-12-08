#!/usr/bin/env python3
"""Certify the fixed bump-2 row on the moving band K=floor(N**(1/5))."""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal
import math
from pathlib import Path

from flint import arb, ctx
import numpy as np

from bump2_prime_pairs import sieve
import certify_bump2_reverse_triangle as cert
from certify_bump2_joined_branches import emit_bounds
from certify_bump2_outer_gaps import model_mass, model_series_ratio, prefix_masses


STRIP_CELLS = 256
MODEL_SUBCELLS = 4


def floor_fifth_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 4)//5)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**5 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def decompose(weights, full, fresh):
    incoming = full[8]
    total = sum(w*full[k]**2 for k, w in weights)
    carry = incoming**2 * sum(w for k, w in weights if k >= 8)
    carry += sum(w*full[k]**2 for k, w in weights if k < 8)
    new = sum(w*fresh[k]**2 for k, w in weights)
    cross = 2*incoming*sum(w*fresh[k] for k, w in weights)
    return total.intersection(carry + new + cross), carry, new, cross


def model_strips(k, ratio):
    """Enclose the positive model masses in both branches cell by cell."""
    a, width = arb(1)/1000, arb(9)/1000
    panels = STRIP_CELLS*MODEL_SUBCELLS
    error = width*512*(k + arb(1)/100).sqrt()/(24*STRIP_CELLS*panels**2)
    midpoint = [arb(2*i + 1)/(2*panels) for i in range(panels)]
    bump = [cert.bump(t) for t in midpoint]
    result = []
    for side in (1, -1):
        cells = []
        for start in range(0, panels, MODEL_SUBCELLS):
            mass = sum(bump[i]*(k + side*(a + width*midpoint[i])).sqrt()
                       for i in range(start, start + MODEL_SUBCELLS))*width/panels
            cells.append(ratio*(mass - error).union(mass + error).nonnegative_part())
        result.append(cells)
    return result


def strip_energy(K, prefix, branches, strip_models, measure):
    """Enclose the reciprocal-energy integral outside the whole gaps."""
    a, width = arb(1)/1000, arb(9)/1000
    points = [a + width*i/STRIP_CELLS for i in range(STRIP_CELLS + 1)]
    total = arb(0)
    for k in range(K, 2*K + 1):
        for side, slot, start in ((1, 0, k), (-1, 1, k - 1)):
            if (side == 1 and k == 2*K) or (side == -1 and k == K):
                continue
            running = prefix[start]
            arithmetic, model = branches[k][slot], strip_models[k][slot]
            # Both branches are traversed from the outside towards k, so an
            # arithmetic mass decreases the running prefix in either case.
            for i in reversed(range(STRIP_CELLS)):
                x_lo, x_hi = points[i:i+2]
                lo, hi = (k + x_lo, k + x_hi) if side == 1 else (k - x_hi, k - x_lo)
                envelope = running + (-arithmetic[i]).union(model[i])
                total += measure(lo, hi)*envelope**2
                running += model[i] - arithmetic[i]
            lo, hi = (k, k + a) if side == 1 else (k - a, k)
            total += measure(lo, hi)*running**2
    return total.nonnegative_part()


def evaluate(j, base_primes, series, model, strip_models):
    N = cert.BASE * 2**j
    K = floor_fifth_root(N)
    branches = {}
    full, fresh = prefix_masses(N, base_primes, series, model[:2*K],
                                branch_profiles=(K, STRIP_CELLS, branches))
    cert.log_prime.cache_clear()
    return certify_band(j, N, K, full, fresh, branches, strip_models)


def certify_band(j, N, K, full, fresh, branches, strip_models):
    alpha, beta = 1/arb(N).log(), arb(1)/8
    inverse_tail = cert.inverse_weight_tail(N, alpha, beta)
    scale = (2*arb.pi()/cert.output_norm_sq(N, alpha, beta)).sqrt()

    def measure(lo, hi):
        return inverse_tail(lo) - inverse_tail(hi)

    r = arb(1)/100
    weights = [(k, 1/arb(K*k*k)) for k in range(K, 2*K)]
    gap_weights = [(k, measure(k + r, k + 1 - r)) for k in range(K, 2*K)]
    mean, carry, new, cross = decompose(weights, full, fresh)
    gap, gap_carry, gap_new, gap_cross = decompose(gap_weights, full, fresh)
    strips = strip_energy(K, full, branches, strip_models, measure)

    row = dict(j=j, N=N, K=K, last_shift=2*K-1)
    for label, value in (
        ("F8", full[8]), ("mean_square", mean), ("rms", mean.nonnegative_part().sqrt()),
        ("carry_mean_square", carry), ("new_mean_square", new), ("cross_mean_square", cross),
        ("q_gap", scale*gap.nonnegative_part().sqrt()),
        ("q_gap_carry", scale*gap_carry.nonnegative_part().sqrt()),
        ("q_gap_new", scale*gap_new.nonnegative_part().sqrt()),
        ("q_gap_cross_squared", scale**2*gap_cross),
        ("q_full_band", scale*(gap + strips).nonnegative_part().sqrt()),
    ):
        emit_bounds(row, label, value)
    row["q_full_band_lo"] = max(row["q_full_band_lo"], row["q_gap_lo"], key=Decimal)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--j", type=int, nargs="+", default=list(range(17)))
    parser.add_argument("--output", type=Path, default=cert.DATA / "bump2_moving_band.csv")
    args = parser.parse_args()
    if min(args.j) < 0:
        parser.error("--j must be nonnegative")
    max_N = cert.BASE * 2**max(args.j)
    max_shift = 2*floor_fifth_root(max_N)
    if (max_shift + 1)*max_N >= 2**63:
        parser.error("the largest partner exceeds the int64 sieve range")
    ctx.prec = 128
    cert.DIGITS = 21
    bound = max(cert.PRIME_CUTOFF, math.isqrt((max_shift + 1)*max_N))
    prime, _ = sieve(bound)
    base_primes = np.flatnonzero(prime)
    series = cert.singular_series(prime)
    shifts = range(1, max_shift + 1)
    model = [model_mass(k, base_primes) for k in shifts]
    first_strip = floor_fifth_root(cert.BASE * 2**min(args.j))
    strip_models = {k: model_strips(k, model_series_ratio(k, base_primes))
                    for k in range(first_strip, max_shift + 1)}
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = None
        for j in args.j:
            row = evaluate(j, base_primes, series, model, strip_models)
            if writer is None:
                writer = csv.DictWriter(stream, fieldnames=list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            stream.flush()
            print(f"j={j} K={row['K']} RMS [{row['rms_lo']}, {row['rms_hi']}], "
                  f"q_gap [{row['q_gap_lo']}, {row['q_gap_hi']}]", flush=True)


if __name__ == "__main__":
    main()
