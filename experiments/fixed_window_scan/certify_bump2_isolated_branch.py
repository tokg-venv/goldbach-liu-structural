#!/usr/bin/env python3
"""Optimize and certify the fixed bump against an isolated input branch."""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal
import math
from pathlib import Path

from flint import arb, ctx

from bump2_prime_pairs import BRANCHES, sieve, sieve_limit
import certify_bump2_reverse_triangle as cert

DOMINANT_SHIFTS = {10: 5, 11: 3, 12: 5}


def branch_interval(k, side, denominator):
    """Endpoints of an isolated branch on the common integer grid."""
    return tuple(sorted(k*denominator + side*(denominator//d) for d in (1000, 100)))


def certify_modulus(j, branches, prime, powers, series, *, compare_full=False):
    N = cert.BASE * 2**j
    alpha, beta = 1 / arb(N).log(), arb(1)/8
    denominator = math.lcm(N, 2000*cert.PANELS, 10)
    source_branches = BRANCHES if compare_full else branches
    arithmetic = cert.arithmetic_events(N, denominator, series, prime, powers, source_branches)
    model = cert.model_events(denominator, source_branches)
    weight_tail = cert.inverse_weight_tail(N, alpha, beta)
    f_norm_sq = cert.output_norm_sq(N, alpha, beta)
    if not f_norm_sq > 0:
        raise ArithmeticError("The output Hardy norm was not enclosed away from zero")
    normalization = (2 * arb.pi() / f_norm_sq).sqrt()
    length = arb(9)/1000

    if compare_full:
        events = [atom for shifts in (arithmetic, model) for shift in shifts for atom in shift]
        weight = weight_tail(arb(1)/2) - weight_tail(arb(41)/5)
        step = cert.step_norm(events, denominator, weight_tail, weight)
        transport, midpoint = cert.model_errors(range(1, 9), weight_tail, weight)
        error = transport + midpoint
        full_norm = (step - error).union(step + error)
        if not full_norm > 0:
            raise ArithmeticError("The full-window norm was not enclosed away from zero")
        full_score = normalization * full_norm

    rows = []
    for k, side in branches:
        # The two images of [1/1000, 1/100] lie on this exact integer grid.
        left, right = branch_interval(k, side, denominator)
        events = [atom for atom in arithmetic[k - 1] + model[k - 1]
                  if left <= atom[0] <= right]
        weight = weight_tail(arb(left)/denominator) - weight_tail(arb(right)/denominator)
        step = cert.step_norm(events, denominator, weight_tail, weight, interval=(left, right))
        # On either side of a midpoint, the cumulative transport error is
        # bounded by the mass between that point and the nearer cell endpoint.
        transport = 3 * length / (2*cert.PANELS) * weight.sqrt()
        midpoint = length * 1250 / (24*cert.PANELS**2) * weight.sqrt()
        error = transport + midpoint
        branch_norm = (step - error).union(step + error)
        score = normalization * branch_norm
        row = dict(
            j=j, N=N, k=k, side="+" if side == 1 else "-",
            q_lo=cert.decimal_endpoint(score, upper=False),
            q_hi=cert.decimal_endpoint(score, upper=True),
            step_norm_lo=cert.decimal_endpoint(step, upper=False),
            step_norm_hi=cert.decimal_endpoint(step, upper=True),
            transport_error_hi=cert.decimal_endpoint(transport, upper=True),
            midpoint_error_hi=cert.decimal_endpoint(midpoint, upper=True),
        )
        if compare_full:
            # The output and singular-series normalization cancel in this ratio.
            ratio = branch_norm / full_norm
            row.update(
                q_full_lo=cert.decimal_endpoint(full_score, upper=False),
                q_full_hi=cert.decimal_endpoint(full_score, upper=True),
                retention_lo=cert.decimal_endpoint(ratio, upper=False),
                retention_hi=cert.decimal_endpoint(ratio, upper=True),
            )
        rows.append(row)
    return rows


def write_csv(path, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=cert.DATA)
    args = parser.parse_args()
    ctx.prec = 128
    max_j = max(DOMINANT_SHIFTS)
    limit = max(cert.PRIME_CUTOFF, sieve_limit(cert.BASE * 2**max_j))
    print(f"Preparing prime and prime-power sieve through {limit:,}", flush=True)
    prime, powers = sieve(limit)
    series = cert.singular_series(prime)

    comparisons = []
    for j, k in DOMINANT_SHIFTS.items():
        rows = certify_modulus(j, ((k, 1), (k, -1)), prime, powers, series, compare_full=True)
        comparisons.extend(rows)
        for row in rows:
            print(f"j={j} k={k}{row['side']} q in ({row['q_lo']}, {row['q_hi']})",
                  flush=True)
    write_csv(args.output_dir / "bump2_isolated_branch_comparison.csv", comparisons)

    selected = max(comparisons, key=lambda row: Decimal(row["q_lo"]))
    k, side = selected["k"], 1 if selected["side"] == "+" else -1
    print(f"Backscan branch k={k}{selected['side']}", flush=True)
    previous = {row["j"]: row for row in comparisons
                if row["k"] == k and row["side"] == selected["side"]}
    scan = []
    for j in range(max_j + 1):
        if j in previous:
            row = {key: value for key, value in previous[j].items()
                   if key not in ("q_full_lo", "q_full_hi", "retention_lo", "retention_hi")}
        else:
            row, = certify_modulus(j, ((k, side),), prime, powers, series)
        scan.append(row)
        print(f"j={j} fixed branch q in ({row['q_lo']}, {row['q_hi']})", flush=True)
    write_csv(args.output_dir / "bump2_isolated_branch_backscan.csv", scan)


if __name__ == "__main__":
    main()
