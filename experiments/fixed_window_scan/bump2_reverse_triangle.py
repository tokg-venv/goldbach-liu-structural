#!/usr/bin/env python3
"""Scan the first-shift reverse-triangle bound for the fixed second bump."""
from __future__ import annotations

import argparse
import math
from pathlib import Path

import numpy as np
from scipy.linalg import solveh_banded

import joint_output_scan as joint
from joint_shift_ablation import BUMP_2


def primitive_scores(loads, stiffness, scale):
    """Use the resistance-weighted centered cumulative load on the P1 mesh."""
    diagonal, subdiagonal = stiffness
    conductance = np.r_[diagonal[0] + subdiagonal[0], -subdiagonal[:-1],
                        diagonal[-1] + subdiagonal[-2]]
    resistance = 1 / conductance
    primitive = np.column_stack([np.zeros(len(loads)), np.cumsum(loads, axis=1)])
    center = primitive @ resistance / resistance.sum()
    return np.linalg.norm((primitive - center[:, None]) * np.sqrt(resistance), axis=1) / scale


def scan_point(N, Lam, fine):
    alpha, beta = 1 / math.log(N), 0.125
    f = joint.BumpWindow(N, joint.SUPPORTS[BUMP_2])
    nodes = joint.input_nodes(fine)
    dof = joint.L2.dof_map(nodes)
    arithmetic = joint.S.rows_arithmetic(N, nodes, dof, Lam, joint.gap.K, f=f.f)
    model = [rows[BUMP_2] for rows in joint.model_loads_by_shift(N, nodes)]
    first = arithmetic[0] + model[0]
    rest = sum(arithmetic[1:]) + sum(model[1:])
    loads = np.array([first, rest, first + rest])
    stiffness, _ = joint.L2.build_Mg(nodes, N, alpha, beta)
    scale = math.sqrt(joint.RF.norm_formula(f, N, alpha, beta)) * joint.L2.S_sing(N)

    scores = primitive_scores(loads, stiffness, scale)
    inverse_loads = solveh_banded(stiffness, loads.T, lower=True)
    direct = np.sqrt(np.einsum("ij,ji->i", loads, inverse_loads)) / scale
    np.testing.assert_allclose(scores, direct, rtol=2e-8)
    first_score, rest_score, full_score = map(float, scores)
    assert abs(first_score - rest_score) <= full_score <= first_score + rest_score
    return dict(N=N, q1=first_score, q2_to_8=rest_score, q_full=full_score,
                q1_minus_q2_to_8=first_score - rest_score)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--doublings", type=int, default=9)
    parser.add_argument("--fine", type=int, choices=(4001, 8001), default=4001)
    parser.add_argument("--output", type=Path, default=joint.DATA / "bump2_reverse_triangle.csv")
    args = parser.parse_args()
    if args.doublings < 0:
        parser.error("--doublings must be nonnegative")
    moduli = [joint.gap.DOUBLING_BASE * 2**j for j in range(args.doublings + 1)]
    sieve_end = int(joint.S.B * moduli[-1]) + 10
    print(f"Preparing Lambda sieve through {sieve_end:,}", flush=True)
    Lam = joint.L2.sieve_Lambda(sieve_end)
    rows = []
    for j, N in enumerate(moduli):
        row = {"j": j, **scan_point(N, Lam, args.fine)}
        rows.append(row)
        print(f"j={j} N={N} q1={row['q1']:.9e} q2:8={row['q2_to_8']:.9e} "
              f"difference={row['q1_minus_q2_to_8']:+.9e} q_full={row['q_full']:.9e}",
              flush=True)
    joint.gap.write_csv(args.output, rows, list(rows[0]))


if __name__ == "__main__":
    main()
