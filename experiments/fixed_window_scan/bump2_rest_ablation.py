#!/usr/bin/env python3
"""Attribute the higher shifts and certify the score after one shift is removed."""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal
import math
from pathlib import Path

from flint import ctx
import numpy as np
from scipy.linalg import solveh_banded

from bump2_prime_pairs import sieve, sieve_limit
from bump2_reverse_triangle import fixed_bump_problem, primitive_scores
import certify_bump2_reverse_triangle as cert
import joint_output_scan as joint

EXPONENTS = (10, 11, 12)
REST = tuple(range(2, 9))


def analyze(j, prime, powers, fine):
    N = cert.BASE * 2**j
    arithmetic, model, stiffness, scale = fixed_bump_problem(N, prime, powers, fine)
    rows = arithmetic + model
    rest_load = rows[1:].sum(axis=0)
    representer = solveh_banded(stiffness, rest_load, lower=True)
    norm = math.sqrt(float(rest_load @ representer))
    # All seven contributions use this same input of unit energy.
    optimal_input = representer / norm
    energy = optimal_input @ joint.L2.band_mv(stiffness, optimal_input)
    np.testing.assert_allclose(energy, 1, rtol=2e-8)
    ar = (arithmetic[1:] @ optimal_input) / scale
    md = (model[1:] @ optimal_input) / scale
    total = ar + md
    np.testing.assert_allclose(total.sum(), norm / scale, rtol=2e-9)
    removed = REST[int(np.argmax(total))]
    remaining = tuple(k for k in REST if k != removed)
    remaining_load = rows[np.array(remaining) - 1].sum(axis=0)
    loads = np.array([rows[0], rest_load, remaining_load])
    optimized = solveh_banded(stiffness, loads.T, lower=True)
    scores = np.sqrt(np.einsum("ij,ji->i", loads, optimized)) / scale
    np.testing.assert_allclose(scores, primitive_scores(loads, stiffness, scale), rtol=2e-8)
    q1, q_rest, q_remaining = map(float, scores)
    split = [dict(j=j, N=N, k=k, arithmetic=a, signed_model=m, total=t)
             for k, a, m, t in zip(REST, ar, md, total, strict=True)]
    return dict(j=j, N=N, removed_k=removed, q1_p1=q1, q2_to_8_p1=q_rest,
                q_remaining_p1=q_remaining, margin_p1=q_remaining-q1), remaining, split


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fine", type=int, choices=(4001, 8001), default=4001)
    parser.add_argument("--output-dir", type=Path, default=joint.DATA)
    args = parser.parse_args()
    ctx.prec = 128
    limit = max(cert.PRIME_CUTOFF, sieve_limit(cert.BASE * 2**max(EXPONENTS)))
    print(f"Preparing prime and prime-power sieve through {limit:,}", flush=True)
    prime, powers = sieve(limit)
    series = cert.singular_series(prime)
    with (joint.DATA / "bump2_reverse_triangle_extension.csv").open(newline="", encoding="utf-8") as stream:
        reference = {int(row["j"]): row for row in csv.DictReader(stream)}
    results, contributions = [], []
    for j in EXPONENTS:
        numeric, remaining, split = analyze(j, prime, powers, args.fine)
        if args.fine == 4001:
            ref = reference[j]
            np.testing.assert_allclose([numeric["q1_p1"], numeric["q2_to_8_p1"]],
                                       [float(ref["q1"]), float(ref["q2_to_8"])], rtol=2e-8)
        bound = cert.certify(j, prime, powers, series, comparison=("q_remaining", remaining))
        margin_lo = Decimal(bound["q_remaining_lo"]) - Decimal(bound["q1_hi"])
        margin_hi = Decimal(bound["q_remaining_hi"]) - Decimal(bound["q1_lo"])
        row = {**numeric, **bound, "remaining_minus_q1_lo": format(margin_lo, "f"),
               "remaining_minus_q1_hi": format(margin_hi, "f")}
        results.append(row)
        contributions.extend(split)
        print(f"j={j}, drop k={numeric['removed_k']}, q_remaining={numeric['q_remaining_p1']:.9e}, "
              f"continuous margin in ({margin_lo:.12f}, {margin_hi:.12f})", flush=True)
    for name, rows in (
        ("bump2_rest_drop_certificate.csv", results),
        ("bump2_rest_shift_contributions.csv", contributions),
    ):
        joint.gap.write_csv(args.output_dir / name, rows, list(rows[0]))


if __name__ == "__main__":
    main()
