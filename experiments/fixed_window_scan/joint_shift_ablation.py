#!/usr/bin/env python3
"""Compare bump 2 and the five-bump span with and without the first shift."""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from scipy.linalg import solveh_banded

import joint_output_scan as joint
from joint_rebound import EXPONENTS, shift_problem

SELECTIONS = (
    ("full", slice(None)),
    ("k1_only", slice(0, 1)),
    ("without_k1", slice(1, None)),
)
BUMP_2 = 1


def analyze(j, Lam, fine):
    N = joint.gap.DOUBLING_BASE * 2**j
    arithmetic, model, stiffness, norm_sq = shift_problem(N, Lam, fine)
    singular_series = joint.L2.S_sing(N)
    shift_numbers = np.arange(1, joint.gap.K + 1)
    fixed = np.zeros(len(norm_sq))
    fixed[BUMP_2] = 1 / math.sqrt(norm_sq[BUMP_2])

    scores = []
    contributions = []
    for case, selection in SELECTIONS:
        ar_rows = arithmetic[selection]
        md_rows = model[selection]
        load = ar_rows.sum(axis=0) + md_rows.sum(axis=0)
        inverse_load = solveh_banded(stiffness, load.T, lower=True)
        gram = load @ inverse_load
        gram = (gram + gram.T) / 2
        _, optimal = joint.optimal_output(gram, norm_sq)
        for output, coefficients in (("bump2", fixed), ("joint", optimal)):
            shares = norm_sq * coefficients**2
            output_norm = math.sqrt(float(shares.sum()))
            value = math.sqrt(float(coefficients @ gram @ coefficients))
            q = value / (singular_series * output_norm)
            # This is the optimizer for this selection and this output.
            input_vector = inverse_load @ coefficients / value
            input_energy = input_vector @ joint.L2.band_mv(stiffness, input_vector)
            np.testing.assert_allclose(input_energy, 1.0, rtol=2e-8)
            ar_parts = (ar_rows @ input_vector) @ coefficients / (singular_series * output_norm)
            model_parts = (md_rows @ input_vector) @ coefficients / (singular_series * output_norm)
            np.testing.assert_allclose((ar_parts + model_parts).sum(), q, rtol=2e-9)
            scores.append(dict(
                j=j, N=N, case=case, output=output, q=q,
                bump2_share=shares[BUMP_2] / shares.sum(),
                **{f"f{i}": c for i, c in enumerate(coefficients, start=1)},
            ))
            for k, ar, md in zip(shift_numbers[selection], ar_parts, model_parts, strict=True):
                contributions.append(dict(
                    j=j, N=N, case=case, output=output, k=k,
                    arithmetic=ar, signed_model=md, total=ar + md,
                ))
    return scores, contributions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=joint.DATA)
    parser.add_argument("--fine", type=int, choices=(4001, 8001), default=4001)
    args = parser.parse_args()
    last_N = joint.gap.DOUBLING_BASE * 2**max(EXPONENTS)
    Lam = joint.L2.sieve_Lambda(int(joint.S.B * last_N) + 10)
    with (joint.DATA / "joint_output_doubling.csv").open(newline="", encoding="utf-8") as stream:
        reference = {int(row["j"]): float(row["q_joint"]) for row in csv.DictReader(stream)}
    scores = []
    contributions = []
    for j in EXPONENTS:
        points, parts = analyze(j, Lam, args.fine)
        if args.fine == 4001:
            full = next(row["q"] for row in points
                        if row["case"] == "full" and row["output"] == "joint")
            np.testing.assert_allclose(full, reference[j], rtol=2e-8)
        scores.extend(points)
        contributions.extend(parts)
        for row in points:
            print(f"j={j} {row['case']} {row['output']} q={row['q']:.9e}", flush=True)
    for name, rows in (
        ("j6_shift_ablation.csv", scores),
        ("j6_shift_ablation_contributions.csv", contributions),
    ):
        joint.gap.write_csv(args.output_dir / name, rows, list(rows[0]))


if __name__ == "__main__":
    main()
