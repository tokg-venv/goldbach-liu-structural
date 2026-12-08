#!/usr/bin/env python3
"""Certify the gap-only derivative optimum and a fixed pair of gaps."""
from __future__ import annotations

import argparse
import csv
from itertools import combinations
from pathlib import Path

from flint import arb, ctx

from bump2_prime_pairs import prime_pairs, sieve, sieve_limit
import certify_bump2_reverse_triangle as cert
from certify_bump2_isolated_branch import write_csv
from certify_bump2_joined_branches import emit_bounds, stored_interval

LATEST = (10, 11, 12)
GAPS = tuple(range(1, 8))
PAIRS = tuple(combinations(GAPS, 2))


def read_csv(path):
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def earlier_gap_data(N, prime, powers, series, model_masses, weight_tail):
    """Enclose each plateau using total normalized masses up through that shift."""
    arithmetic = cert.arithmetic_events(N, N, series, prime, powers)
    midpoint_mass_error = (arb(9)/1000) * 1250 / (24*cert.PANELS**2)
    prefix = arb(0)
    data = {}
    for k in GAPS:
        prefix += sum(mass for _, mass in arithmetic[k - 1]) + model_masses[k - 1]
        error = 2*k*midpoint_mass_error
        weight = weight_tail(k+arb(1)/100) - weight_tail(k+1-arb(1)/100)
        data[k] = weight, (prefix - error).union(prefix + error)
    return data


def pair_data(gaps, normalization):
    total_weight = sum(w for w, _ in gaps.values())
    pairs = {}
    for i, j in PAIRS:
        wi, pi = gaps[i]
        wj, pj = gaps[j]
        delta = pj - pi
        distance = delta.abs_lower().union(delta.abs_upper())
        numerator = normalization**2 * wi * wj * distance**2
        energy = (numerator / total_weight).nonnegative_part()
        pair_score = normalization * (wi*wj/(wi+wj)).sqrt() * distance
        pairs[i, j] = delta, energy, pair_score
    gap_energy = sum(energy for _, energy, _ in pairs.values()).nonnegative_part()
    # Independently enclose the same energy by optimizing the common center.
    mean = sum(w*p for w, p in gaps.values()) / total_weight
    centered = normalization**2 * sum(w*(p-mean)**2 for w, p in gaps.values())
    return pairs, gap_energy.intersection(centered).sqrt()


def uniform_pair_coefficient(i, j):
    """Analytic floor for q_pair / |P_j - P_i| on the doubling family."""
    weights = {k: ((k+arb(1)/100)**(-2) - (k+1-arb(1)/100)**(-2))/2 for k in GAPS}
    exp_minus_two = arb(-2).exp()
    lower_weight = exp_minus_two * arb(8)**(-2/arb(cert.BASE).log())
    # On the second bump, |f| <= 1 and |df/dx| <= 16/(9/1000).
    length = arb(9)/1000
    norm_integral_bound = length * (arb(1)/2 + arb(1)/100 * 16/length)**2
    normalization_lower = 2*arb.pi() / (arb(1).exp()*norm_integral_bound.sqrt())
    return normalization_lower * (
        lower_weight * weights[i]*weights[j]/(weights[i]+weights[j])
    ).sqrt()


def fixed_pair_arithmetic(N, fixed, prime, powers, series):
    """Split the prime-pair counts into antisymmetric and common parts."""
    first, last = fixed
    shifts = range(first + 1, last + 1)
    branches = tuple((k, side) for k in shifts for side in (1, -1))
    signed, common = arb(0), arb(0)
    for k, side, m, _, base, other in prime_pairs(N, prime, powers, branches):
        x = arb(m)/N
        root_sum = (k+x).sqrt() + (k-x).sqrt()
        mass = cert.log_prime(base) * cert.log_prime(other) * cert.bump(
            arb(1000*m - N)/(9*N),
        ) / (N*series)
        signed += side * mass * root_sum/2
        common += mass * x/root_sum
    return signed, common


def fixed_pair_channels(j, fixed, prime, powers, series, model_masses):
    """Split the exact plateau difference into antisymmetric and common counts."""
    N = cert.BASE * 2**j
    signed, common = fixed_pair_arithmetic(N, fixed, prime, powers, series)
    shifts = range(fixed[0] + 1, fixed[1] + 1)
    # The two equal model densities cancel in the signed counts. Their
    # common correction is exactly the net two-branch model mass.
    common += sum(model_masses[k - 1] for k in shifts)
    error = 2 * len(shifts) * (arb(9)/1000) * 1250 / (24*cert.PANELS**2)
    return signed, (common - error).union(common + error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=cert.DATA)
    args = parser.parse_args()
    ctx.prec = 128
    cert.DIGITS = 16
    region_rows = read_csv(cert.DATA / "bump2_cross_shift_gap_regions.csv")
    archived = {(int(row["j"]), row["region"]): row for row in region_rows}
    full = {int(row["j"]): stored_interval(row, "q_full")
            for row in read_csv(cert.DATA / "bump2_cross_shift_gap_comparison.csv")}

    prime, powers = sieve(sieve_limit(cert.BASE * 2**max(LATEST)))
    series = cert.singular_series(prime)
    model_masses = [sum(mass for _, mass in events)
                    for events in cert.model_events(2000*cert.PANELS)]
    results = {}
    for j in range(max(LATEST) + 1):
        N = cert.BASE * 2**j
        alpha, beta = 1/arb(N).log(), arb(1)/8
        weight_tail = cert.inverse_weight_tail(N, alpha, beta)
        normalization = (2*arb.pi()/cert.output_norm_sq(N, alpha, beta)).sqrt()
        if j in LATEST:
            gaps = {
                k: (stored_interval(archived[j, f"gap_{k}_{k+1}"], "weight"),
                    stored_interval(archived[j, f"gap_{k}_{k+1}"], "mean"))
                for k in GAPS
            }
        else:
            gaps = earlier_gap_data(N, prime, powers, series, model_masses, weight_tail)
        results[j] = pair_data(gaps, normalization)

    # Choose the fixed pair using only j=10,11,12, then report every earlier point.
    fixed = max(PAIRS, key=lambda ij: min(results[j][0][ij][1].lower() for j in LATEST))
    floor = cert.decimal_endpoint(uniform_pair_coefficient(*fixed), upper=False)
    scores, breakdown = [], []
    for j, (pairs, gap_score) in results.items():
        largest = max(PAIRS, key=lambda ij: pairs[ij][1].lower())
        fixed_difference, _, fixed_score = pairs[fixed]
        summary = dict(j=j, N=cert.BASE*2**j, strongest_pair_i=largest[0],
                       strongest_pair_j=largest[1], fixed_pair_i=fixed[0],
                       fixed_pair_j=fixed[1], uniform_fixed_pair_coefficient_lo=floor)
        emit_bounds(summary, "q_gap", gap_score)
        emit_bounds(summary, "fixed_pair_difference", fixed_difference)
        emit_bounds(summary, "q_fixed_pair_only", fixed_score)
        if j in full:
            emit_bounds(summary, "retention", gap_score/full[j])
        else:
            summary["retention_lo"] = summary["retention_hi"] = ""
        scores.append(summary)

        for (i, k), (delta, energy, _) in pairs.items():
            item = dict(j=j, i=i, k=k)
            emit_bounds(item, "difference", delta)
            emit_bounds(item, "squared_score_term", energy)
            breakdown.append(item)
        print(f"j={j} q_gap ({summary['q_gap_lo']}, {summary['q_gap_hi']}) "
              f"strongest pair={largest}, fixed {fixed} "
              f"({summary['q_fixed_pair_only_lo']}, {summary['q_fixed_pair_only_hi']})",
              flush=True)

    write_csv(args.output_dir / "bump2_gap_derivative_scores.csv", scores)
    write_csv(args.output_dir / "bump2_gap_derivative_pairs.csv", breakdown)
    channels = []
    for j in LATEST:
        signed, common = fixed_pair_channels(j, fixed, prime, powers, series, model_masses)
        difference, _, _ = results[j][0][fixed]
        checked = (signed + common).intersection(difference)
        row = dict(j=j, N=cert.BASE*2**j, i=fixed[0], k=fixed[1])
        emit_bounds(row, "signed_counts", signed)
        emit_bounds(row, "common_centered_counts", common)
        emit_bounds(row, "difference_checked", checked)
        channels.append(row)
    write_csv(args.output_dir / "bump2_gap_fixed_pair_channels.csv", channels)


if __name__ == "__main__":
    main()
