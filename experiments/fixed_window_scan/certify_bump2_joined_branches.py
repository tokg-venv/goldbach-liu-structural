#!/usr/bin/env python3
"""Certify the effect of connecting the two input branches of one shift."""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal
import math
from pathlib import Path

from flint import arb, ctx

from bump2_prime_pairs import sieve, sieve_limit
import certify_bump2_reverse_triangle as cert
from certify_bump2_isolated_branch import DOMINANT_SHIFTS, branch_interval, write_csv


def stored_interval(row, label):
    return arb(row[f"{label}_lo"]).union(arb(row[f"{label}_hi"]))


def emit_bounds(row, label, value):
    row[f"{label}_lo"] = cert.decimal_endpoint(value, upper=False)
    row[f"{label}_hi"] = cert.decimal_endpoint(value, upper=True)


def compare(j, k, prime, powers, series, prior):
    N = cert.BASE * 2**j
    alpha, beta = 1 / arb(N).log(), arb(1)/8
    denominator = math.lcm(N, 2000*cert.PANELS, 10)
    branches = ((k, -1), (k, 1))
    minus, plus = [branch_interval(k, side, denominator) for _, side in branches]
    hull = (minus[0], plus[1])
    gap = (minus[1], plus[0])
    arithmetic = cert.arithmetic_events(N, denominator, series, prime, powers, branches)
    model = cert.model_events(denominator, branches)
    events = arithmetic[k - 1] + model[k - 1]
    weight_tail = cert.inverse_weight_tail(N, alpha, beta)

    def measure(interval):
        left, right = interval
        return weight_tail(arb(left)/denominator) - weight_tail(arb(right)/denominator)

    weight = measure(hull)
    first, second = cert.step_moments(events, denominator, weight_tail, interval=hull)
    step = cert.centered_step_norm(first, second, weight)
    length = arb(9)/1000
    transport = 3 * length / (2*cert.PANELS) * (measure(minus) + measure(plus)).sqrt()
    panel_mass_error = length * 1250 / (24*cert.PANELS**2)
    midpoint = 2 * panel_mass_error * weight.sqrt()
    error = transport + midpoint
    hull_norm = (step - error).union(step + error)
    normalization = (2*arb.pi() / cert.output_norm_sq(N, alpha, beta)).sqrt()
    joined = normalization * hull_norm

    pos, neg = (prior[j, side] for side in ("+", "-"))
    assert all(int(p["N"]) == N and int(p["k"]) == k for p in (pos, neg))
    q_pos, q_neg = stored_interval(pos, "q"), stored_interval(neg, "q")
    best = max(q_pos.lower(), q_neg.lower()).union(max(q_pos.upper(), q_neg.upper()))
    disconnected = (q_pos**2 + q_neg**2).sqrt()
    assert all(pos[f"q_full_{s}"] == neg[f"q_full_{s}"] for s in ("lo", "hi"))
    full = stored_interval(pos, "q_full")

    # The model transport vanishes on the middle gap. Only the left
    # branch's total midpoint mass error can affect the primitive there.
    gap_step_value = sum(mass for u, mass in events if u <= gap[0])
    gap_value = (gap_step_value - panel_mass_error).union(gap_step_value + panel_mass_error)
    step_mean = first / weight
    mean_error = error / weight.sqrt()
    mean = (step_mean - mean_error).union(step_mean + mean_error)
    gap_energy = normalization**2 * measure(gap) * (gap_value - mean)**2
    gain = joined - disconnected
    energy_gain = joined**2 - disconnected**2
    if not energy_gain > 0:
        raise ArithmeticError("Refine the enclosure to separate joined and disconnected scores")

    row = dict(j=j, N=N, k=k)
    for label, interval in (
        ("q_positive", q_pos), ("q_negative", q_neg), ("q_best_single", best),
        ("q_disconnected", disconnected), ("q_joined", joined), ("q_full", full),
        ("retention_disconnected", disconnected/full), ("retention_joined", joined/full),
        ("joining_gain", gain), ("share_of_single_loss_recovered_by_joining", gain/(full-best)),
        ("gap_energy_share_of_joining_gain", gap_energy/energy_gain),
    ):
        emit_bounds(row, label, interval)
    row["joined_transport_error_hi"] = cert.decimal_endpoint(transport, upper=True)
    row["joined_midpoint_error_hi"] = cert.decimal_endpoint(midpoint, upper=True)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=cert.DATA / "bump2_joined_branch_comparison.csv")
    args = parser.parse_args()
    ctx.prec = 128
    limit = max(cert.PRIME_CUTOFF, sieve_limit(cert.BASE * 2**max(DOMINANT_SHIFTS)))
    print(f"Preparing prime and prime-power sieve through {limit:,}", flush=True)
    prime, powers = sieve(limit)
    series = cert.singular_series(prime)
    with (cert.DATA / "bump2_isolated_branch_comparison.csv").open(newline="", encoding="utf-8") as f:
        prior = {(int(row["j"]), row["side"]): row for row in csv.DictReader(f)}
    rows = []
    for j, k in DOMINANT_SHIFTS.items():
        row = compare(j, k, prime, powers, series, prior)
        rows.append(row)
        print(f"j={j} k={k}: disconnected ({row['q_disconnected_lo']}, {row['q_disconnected_hi']}), "
              f"joined ({row['q_joined_lo']}, {row['q_joined_hi']})", flush=True)
    write_csv(args.output, rows)


if __name__ == "__main__":
    main()
