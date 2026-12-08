#!/usr/bin/env python3
"""Compare and exchange the optimal output windows around the j=6 rebound."""
from __future__ import annotations

import argparse
import csv
import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.linalg import solveh_banded

import joint_output_scan as joint

EXPONENTS = (5, 6, 7)


@dataclass
class OutputFit:
    j: int
    N: int
    singular_series: float
    norm_sq: np.ndarray
    gram: np.ndarray
    coefficients: np.ndarray

    def score(self, coefficients):
        """Optimize the input on this modulus for a given output shape."""
        output_energy = self.norm_sq @ coefficients**2
        value_sq = coefficients @ self.gram @ coefficients
        return math.sqrt(float(value_sq / output_energy)) / self.singular_series


def shift_problem(N, Lam, fine):
    """Build the arithmetic and signed model rows with the two Hardy norms."""
    alpha, beta = 1 / math.log(N), 0.125
    nodes = joint.input_nodes(fine)
    dof = joint.L2.dof_map(nodes)
    arithmetic = np.array(joint.S.rows_arithmetic(
        N, nodes, dof, Lam, joint.gap.K, f=joint.basis_values,
    ))
    model = np.array(list(joint.model_loads_by_shift(N, nodes)))
    stiffness, _ = joint.L2.build_Mg(nodes, N, alpha, beta)
    norm_sq = joint.output_norms_squared(N, alpha, beta)
    return arithmetic, model, stiffness, norm_sq


def fit(j, Lam, fine):
    N = joint.gap.DOUBLING_BASE * 2**j
    arithmetic, model, stiffness, norm_sq = shift_problem(N, Lam, fine)
    full_load = arithmetic.sum(axis=0) + model.sum(axis=0)
    inverse_loads = solveh_banded(stiffness, full_load.T, lower=True)
    gram = full_load @ inverse_loads
    gram = (gram + gram.T) / 2
    eigenvalue, coefficients = joint.optimal_output(gram, norm_sq)
    singular_series = joint.L2.S_sing(N)
    output = OutputFit(j, N, singular_series, norm_sq, gram, coefficients)
    output_norm = math.sqrt(float(norm_sq @ coefficients**2))
    # All shifts are evaluated against this same input vector of energy one.
    input_vector = inverse_loads @ coefficients / (math.sqrt(eigenvalue) * output_norm)
    input_energy = input_vector @ joint.L2.band_mv(stiffness, input_vector)
    np.testing.assert_allclose(input_energy, 1, rtol=2e-8)
    ar_parts = (arithmetic @ input_vector) @ coefficients / (singular_series * output_norm)
    model_parts = (model @ input_vector) @ coefficients / (singular_series * output_norm)
    np.testing.assert_allclose((ar_parts + model_parts).sum(),
                               output.score(coefficients), rtol=2e-9)
    shifts = [
        dict(j=j, N=N, k=k, arithmetic=ar, signed_model=md, total=ar + md)
        for k, (ar, md) in enumerate(zip(ar_parts, model_parts), start=1)
    ]
    return output, shifts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=joint.DATA)
    parser.add_argument("--fine", type=int, choices=(4001, 8001), default=4001)
    args = parser.parse_args()
    last_N = joint.gap.DOUBLING_BASE * 2**max(EXPONENTS)
    Lam = joint.L2.sieve_Lambda(int(joint.S.B * last_N) + 10)
    with (joint.DATA / "joint_output_doubling.csv").open(newline="", encoding="utf-8") as stream:
        reference = {int(row["j"]): float(row["q_joint"]) for row in csv.DictReader(stream)}

    fits = []
    shift_rows = []
    share_rows = []
    for j in EXPONENTS:
        output, shifts = fit(j, Lam, args.fine)
        fits.append(output)
        shift_rows.extend(shifts)
        best = output.score(output.coefficients)
        if args.fine == 4001:
            np.testing.assert_allclose(best, reference[j], rtol=2e-8)
        energies = output.norm_sq * output.coefficients**2
        for i, ((lo, hi), coefficient, share) in enumerate(
            zip(joint.SUPPORTS, output.coefficients, energies / energies.sum()), start=1,
        ):
            share_rows.append(dict(j=j, N=output.N, bump=i, left=lo, right=hi,
                                   coefficient=coefficient, norm_sq_share=share))
        print(f"j={j} N={output.N} q={best:.10g}", flush=True)

    transport_rows = []
    for target in fits:
        optimum = target.score(target.coefficients)
        for source in fits:
            score = target.score(source.coefficients)
            transport_rows.append(dict(
                target_j=target.j, target_N=target.N, source_j=source.j, source_N=source.N,
                q=score, fraction_of_target_optimum=score / optimum,
            ))

    for name, rows in (
        ("j6_output_shares.csv", share_rows),
        ("j6_cross_windows.csv", transport_rows),
        ("j6_shift_contributions.csv", shift_rows),
    ):
        joint.gap.write_csv(args.output_dir / name, rows, list(rows[0]))


if __name__ == "__main__":
    main()
