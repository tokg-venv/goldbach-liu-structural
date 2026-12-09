#!/usr/bin/env python3
"""Certify a fixed Hardy witness with exactly cancelling model integrals."""
from __future__ import annotations

import argparse
from pathlib import Path

from flint import arb, ctx

from bump2_prime_pairs import sieve, sieve_limit
import certify_bump2_reverse_triangle as cert
from certify_bump2_gap_pair import fixed_pair_arithmetic, read_csv
from certify_bump2_isolated_branch import write_csv
from certify_bump2_joined_branches import emit_bounds, stored_interval

PAIR = (1, 5)
LAST_EXPONENT = 12
INPUT_PANELS = 256


def inverse_cube_mass(a, b):
    return (a**(-2) - b**(-2))/2


def shift_profile(k, u):
    """psi = g/sqrt(u) on an active shift window."""
    return (1 + (2*k/u - 1).sqrt())/2


def witness_pieces():
    """Fixed shift profiles and gap slopes psi'(u) = slope/u^3."""
    shifts, gaps = [], []
    previous_u, previous_value = arb(101)/100, arb(0)
    for k in range(PAIR[0] + 1, PAIR[1] + 1):
        left, right = arb(100*k - 1)/100, arb(100*k + 1)/100
        left_value = shift_profile(k, left)
        slope = (left_value - previous_value)/inverse_cube_mass(previous_u, left)
        gaps.append((previous_u, left, slope))
        shifts.append((k, left, right))
        previous_u, previous_value = right, shift_profile(k, right)
    right = arb(599)/100
    slope = -previous_value/inverse_cube_mass(previous_u, right)
    gaps.append((previous_u, right, slope))
    return shifts, gaps


def weighted_integral(left, right, weight, mass, panels):
    """Enclose an increasing weight integrated against a positive measure."""
    total = arb(0)
    width = (right - left)/panels
    a = left
    for i in range(1, panels + 1):
        b = left + i*width
        total += weight(a).union(weight(b)) * mass(a, b)
        a = b
    return total


def input_norm_sq(weight, pieces, panels):
    shifts, gaps = pieces
    energy = arb(0)
    for k, left, right in shifts:
        def measure(a, b):
            return ((2*k-a)/(2*k-b)).log()
        energy += arb(k*k)/4 * weighted_integral(left, right, weight, measure, panels)
    for left, right, slope in gaps:
        energy += slope**2 * weighted_integral(left, right, weight, inverse_cube_mass, panels)
    return energy/(2*arb.pi())


def uniform_conversion(pieces):
    # The output support is below 1. The input support is below 6.
    e_squared = arb(2).exp()
    input_weight = e_squared * arb(6)**(2/arb(cert.BASE).log())
    f_upper = cert.bump2_norm_sq(lambda _: e_squared)
    g_upper = input_norm_sq(lambda _: input_weight, pieces, panels=1)
    return 1 / (f_upper * g_upper).sqrt()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=cert.DATA / "bump2_symmetric_witness.csv")
    parser.add_argument(
        "--data-dir", type=Path, default=None,
        help="directory holding bump2_gap_derivative_scores.csv and "
             "bump2_gap_fixed_pair_channels.csv; default: committed data",
    )
    parser.add_argument(
        "--last-exponent", type=int, default=LAST_EXPONENT,
        help="last doubling exponent j to certify (default: 12)",
    )
    args = parser.parse_args()
    data_dir = cert.DATA if args.data_dir is None else args.data_dir
    cert.DATA = data_dir
    ctx.prec = 128
    cert.DIGITS = 16
    previous = {int(row["j"]): row for row in
                read_csv(data_dir / "bump2_gap_derivative_scores.csv")}
    archived = {int(row["j"]): stored_interval(row, "signed_counts") for row in
                read_csv(data_dir / "bump2_gap_fixed_pair_channels.csv")}

    limit = sieve_limit(cert.BASE * 2**args.last_exponent)
    print(f"Preparing prime and prime-power sieve through {limit:,}", flush=True)
    prime, powers = sieve(limit)
    series = cert.singular_series(prime)
    pieces = witness_pieces()
    floor = cert.decimal_endpoint(uniform_conversion(pieces), upper=False)
    rows = []
    for j in range(args.last_exponent + 1):
        N = cert.BASE * 2**j
        alpha, beta = 1/arb(N).log(), arb(1)/8

        def weight(u):
            x = N*u
            return 1 / (x**(-2*alpha) + x**(-2*beta))

        signed, _ = fixed_pair_arithmetic(N, PAIR, prime, powers, series)
        if j in archived:
            signed = signed.intersection(archived[j])
        f_sq = cert.bump2_norm_sq(weight)
        g_sq = input_norm_sq(weight, pieces, panels=INPUT_PANELS)
        if not (f_sq > 0 and g_sq > 0):
            raise ArithmeticError("The Hardy norm intervals must be positive")
        absolute_count = signed.abs_lower().union(signed.abs_upper())
        score = absolute_count / (f_sq*g_sq).sqrt()
        row = dict(j=j, N=N, uniform_conversion_lo=floor)
        for label, value in (
            ("signed_counts", signed), ("f_norm_sq", f_sq), ("g_norm_sq", g_sq),
            ("q_fixed_symmetric", score),
        ):
            emit_bounds(row, label, value)
        if j in previous:
            previous_score = stored_interval(previous[j], "q_fixed_pair_only")
            emit_bounds(row, "ratio_to_two_gap_score", score/previous_score)
        else:
            row["ratio_to_two_gap_score_lo"] = ""
            row["ratio_to_two_gap_score_hi"] = ""
        rows.append(row)
        print(f"j={j} signed count ({row['signed_counts_lo']}, {row['signed_counts_hi']}), "
              f"normalized witness ({row['q_fixed_symmetric_lo']}, {row['q_fixed_symmetric_hi']})",
              flush=True)
    write_csv(args.output, rows)


if __name__ == "__main__":
    main()
