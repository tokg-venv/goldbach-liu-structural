#!/usr/bin/env python3
"""Certify the Green gain from joining all eight shift windows."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import math
from pathlib import Path

from flint import arb, ctx

from bump2_prime_pairs import sieve, sieve_limit
import certify_bump2_reverse_triangle as cert
from certify_bump2_isolated_branch import DOMINANT_SHIFTS, branch_interval, write_csv
from certify_bump2_joined_branches import emit_bounds


@dataclass
class Region:
    name: str
    left: int
    right: int
    weight: arb
    mean: arb


def enlarged(value, radius):
    return (value - radius).union(value + radius)


def mean_energy(regions, center):
    return sum(region.weight * (region.mean - center)**2 for region in regions)


def compare(j, prime, powers, series):
    N = cert.BASE * 2**j
    alpha, beta = 1 / arb(N).log(), arb(1)/8
    denominator = math.lcm(N, 2000*cert.PANELS, 10)
    weight_tail = cert.inverse_weight_tail(N, alpha, beta)
    shifts = tuple(range(1, 9))
    arithmetic = cert.arithmetic_events(N, denominator, series, prime, powers)
    model = cert.model_events(denominator)
    events_by_shift = [a + m for a, m in zip(arithmetic, model, strict=True)]
    events = [event for shift_events in events_by_shift for event in shift_events]
    hulls = [(branch_interval(k, -1, denominator)[0], branch_interval(k, 1, denominator)[1])
             for k in shifts]
    full_interval = (denominator//2, 41*denominator//5)
    connected_interval = (hulls[0][0], hulls[-1][1])
    one_branch_mass_error = (arb(9)/1000) * 1250 / (24*cert.PANELS**2)

    def measure(interval):
        left, right = interval
        return weight_tail(arb(left)/denominator) - weight_tail(arb(right)/denominator)

    def window(events, interval, active_shifts):
        weight = measure(interval)
        first, second = cert.step_moments(events, denominator, weight_tail, interval=interval)
        step = cert.centered_step_norm(first, second, weight)
        transport, midpoint = cert.model_errors(active_shifts, weight_tail, weight)
        # The exact midpoint transport uses at most half a cell on each side.
        error = transport/2 + midpoint
        return enlarged(step, error), enlarged(first/weight, error/weight.sqrt())

    prefix_step = arb(0)
    shift_regions, gaps, local_norms = [], [], []
    for k, (left, right), k_events in zip(shifts, hulls, events_by_shift, strict=True):
        local, local_mean = window(k_events, (left, right), (k,))
        prefix = enlarged(prefix_step, 2*(k - 1)*one_branch_mass_error)
        local_norms.append(local)
        shift_regions.append(Region(f"shift_{k}", left, right, measure((left, right)),
                                    prefix + local_mean))
        prefix_step += sum(mass for _, mass in k_events)
        if k < 8:
            gap = (right, hulls[k][0])
            gaps.append(Region(f"gap_{k}_{k+1}", *gap, measure(gap),
                               enlarged(prefix_step, 2*k*one_branch_mass_error)))
    outer = [Region("left_outer_gap", full_interval[0], connected_interval[0],
                    measure((full_interval[0], connected_interval[0])), arb(0)),
             Region("right_outer_gap", connected_interval[1], full_interval[1],
                    measure((connected_interval[1], full_interval[1])),
                    enlarged(prefix_step, 16*one_branch_mass_error))]

    connected, center = window(events, connected_interval, shifts)
    full, full_center = window(events, full_interval, shifts)
    within = sum(norm**2 for norm in local_norms)
    shift_recentering = mean_energy(shift_regions, center)
    gap_energy = mean_energy(gaps, center)
    between = shift_recentering + gap_energy
    # Check the same squared optimum by direct integration and by the
    # within/between identity, retaining their intersection.
    connected_energy = (connected**2).intersection(within + between)
    between = between.intersection(connected_energy - within)
    full_energy = (full**2).intersection(
        within + mean_energy(shift_regions + gaps + outer, full_center),
    )
    v = 2 * arb.pi() / cert.output_norm_sq(N, alpha, beta)
    q_separated = (v*within).sqrt()
    q_connected = (v*connected_energy).sqrt()
    q_full = (v*full_energy).sqrt()
    shift_share = shift_recentering / between
    gap_share = (gap_energy / between).intersection(1 - shift_share)
    row = dict(j=j, N=N)
    for label, value in (
        ("q_separated", q_separated), ("q_connected", q_connected), ("q_full", q_full),
        ("separated_retention", (within/full_energy).sqrt()),
        ("connected_retention", (connected_energy/full_energy).sqrt()),
        ("amplitude_gain", q_connected-q_separated),
        ("between_squared_score", v*between),
        ("between_share_of_connected_squared_score", 1 - within/connected_energy),
        ("gap_share_of_between", gap_share),
        ("shift_recentering_share_of_between", 1 - gap_share),
        ("between_share_of_full_squared_score", 1 - within/full_energy),
        ("outer_gap_share_of_full_squared_score", mean_energy(outer, full_center)/full_energy),
    ):
        emit_bounds(row, label, value)

    regions = []
    for region in shift_regions + gaps + outer:
        record = dict(j=j, N=N, region=region.name)
        emit_bounds(record, "weight", region.weight)
        emit_bounds(record, "mean", region.mean)
        if connected_interval[0] <= region.left and region.right <= connected_interval[1]:
            emit_bounds(record, "connected_mean_difference_squared_score",
                        v * region.weight * (region.mean-center)**2)
        else:
            record["connected_mean_difference_squared_score_lo"] = ""
            record["connected_mean_difference_squared_score_hi"] = ""
        emit_bounds(record, "full_mean_difference_squared_score",
                    v * region.weight * (region.mean-full_center)**2)
        regions.append(record)
    return row, regions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=cert.DATA)
    args = parser.parse_args()
    ctx.prec = 128
    limit = max(cert.PRIME_CUTOFF, sieve_limit(cert.BASE * 2**max(DOMINANT_SHIFTS)))
    print(f"Preparing prime and prime-power sieve through {limit:,}", flush=True)
    prime, powers = sieve(limit)
    series = cert.singular_series(prime)
    rows, regions = [], []
    for j in DOMINANT_SHIFTS:
        row, by_region = compare(j, prime, powers, series)
        rows.append(row)
        regions.extend(by_region)
        print(f"j={j} separated ({row['q_separated_lo']}, {row['q_separated_hi']}), "
              f"connected ({row['q_connected_lo']}, {row['q_connected_hi']}), "
              f"full ({row['q_full_lo']}, {row['q_full_hi']})", flush=True)
    write_csv(args.output_dir / "bump2_cross_shift_gap_comparison.csv", rows)
    write_csv(args.output_dir / "bump2_cross_shift_gap_regions.csv", regions)


if __name__ == "__main__":
    main()
