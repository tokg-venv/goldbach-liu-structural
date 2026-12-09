#!/usr/bin/env python3
"""Enclose the four centered branch products on the late diagonal and short lags."""
from __future__ import annotations

import argparse
from pathlib import Path

from flint import arb, ctx
import numpy as np

from bump2_prime_pairs import sieve
from certify_bump2_joined_branches import emit_bounds, stored_interval
from certify_bump2_lag_bands import read_rows
from certify_bump2_moving_band import floor_fifth_root
from certify_bump2_outer_gaps import model_series_ratio
import certify_bump2_reverse_triangle as cert
from certify_bump2_shift_cross import read_moments, write_table

EXPONENTS = (13, 16, 17, 18, 19)
MASS_PANELS = 16384
PRODUCTS = ("pp", "pm", "mp", "mm")


def bump_integral():
    """Enclose the unweighted bump integral in its physical coordinate."""
    length = arb(9)/1000
    midpoint = sum(cert.bump(arb(2*i+1)/(2*MASS_PANELS)) for i in range(MASS_PANELS))
    midpoint *= length/MASS_PANELS
    error = 416*length/(24*MASS_PANELS**2)
    return (midpoint-error).union(midpoint+error)


def centered_shifts(j, path, base_primes, series, integral):
    N = cert.BASE*2**j
    K = floor_fifth_root(N)
    start = max(9, (K+1)//2)
    branches = read_moments(path, j, N, K)
    rows, values = [], {}
    for h in range(1, 2*K+1):
        _, _, (plus, _, _) = next(branches)
        _, _, (minus, _, _) = next(branches)
        if not start <= h < 2*K:
            continue
        principal = arb(h).sqrt()*model_series_ratio(h, base_primes)*integral
        x, y = plus/series-principal, minus/series-principal
        difference = ((plus-minus)/series).intersection(x-y)
        values[h] = (x, y, difference)
        row = dict(j=j, h=h)
        for name, value in zip(("centered_plus", "centered_minus", "difference"), values[h], strict=True):
            emit_bounds(row, name, value)
        rows.append(row)
    if next(branches, None) is not None:
        raise ValueError("Unexpected extra branch in the integer moment data")
    cert.log_prime.cache_clear()
    return K, values, rows


def four_products(K, values):
    """Return the signed channel products and an independent net enclosure."""
    weights = {h: sum(1/arb(K*k*k) for k in range(max(h, K), 2*K)) for h in values}
    bins = {label: [0, arb(0), arb(0), arb(0), arb(0), arb(0)]
            for label in ("diagonal", "0_to_1_8", "1_8_to_1_4")}
    for h, (x, y, d) in values.items():
        row = bins["diagonal"]
        w = weights[h]
        for i, value in enumerate((x**2, -x*y, -x*y, y**2, d**2), start=1):
            row[i] += w*value
        row[0] += 1
        for l in range(h+1, min(2*K, h+(K+3)//4)):
            u, v, e = values[l]
            label = "0_to_1_8" if 8*(l-h) < K else "1_8_to_1_4"
            row = bins[label]
            w = 2*weights[l]
            for i, value in enumerate((x*u, -x*v, -y*u, y*v, d*e), start=1):
                row[i] += w*value
            row[0] += 1
    return bins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moments-dir", type=Path, required=True)
    parser.add_argument("--data-dir", type=Path, default=cert.DATA)
    parser.add_argument("--output", type=Path, default=cert.DATA/"bump2_centered_branches.csv")
    parser.add_argument("--shifts", type=Path, default=cert.DATA/"bump2_centered_branch_shifts.csv")
    args = parser.parse_args()
    ctx.prec = 128
    cert.DIGITS = 21
    prime, _ = sieve(cert.PRIME_CUTOFF)
    base_primes = np.flatnonzero(prime)
    series, integral = cert.singular_series(prime), bump_integral()
    previous = {(int(row["j"]), row["lag_lo_eighths"]): row
                for row in read_rows(args.data_dir/"bump2_lag_bands.csv") if row["scope"] == "both_large"}
    rows, shifts = [], []
    for j in EXPONENTS:
        K, values, details = centered_shifts(j, args.moments_dir/f"pairs-{j}.txt", base_primes, series, integral)
        shifts.extend(details)
        for (label, data), key in zip(four_products(K, values).items(), ("", "0", "1"), strict=True):
            count, pp, pm, mp, mm, net = data
            old = stored_interval(previous[j, key], "arithmetic_diagonal" if key == "" else "arithmetic_cross")
            net = net.intersection(pp+pm+mp+mm).intersection(old)
            row = dict(j=j, K=K, large_start=min(values), range=label, pairs=count)
            for name, value in zip((*PRODUCTS, "net"), (pp, pm, mp, mm, net), strict=True):
                emit_bounds(row, name, value)
            rows.append(row)
        print(f"Certified j={j}, K={K}, and {len(values)} centered shifts", flush=True)
    write_table(args.output, rows)
    write_table(args.shifts, shifts)


if __name__ == "__main__":
    main()
