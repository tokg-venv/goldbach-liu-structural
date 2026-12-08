#!/usr/bin/env python3
"""Scan the first-shift reverse-triangle bound for the fixed second bump."""
from __future__ import annotations

import argparse
from functools import cache
import math
from pathlib import Path

import numpy as np
from scipy.linalg import solveh_banded

import joint_output_scan as joint
from bump2_prime_pairs import prime_pairs, sieve, sieve_limit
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


def fixed_bump_problem(N, prime, powers, fine):
    alpha, beta = 1 / math.log(N), 0.125
    f = joint.BumpWindow(N, joint.SUPPORTS[BUMP_2])
    nodes = joint.input_nodes(fine)
    dof = joint.L2.dof_map(nodes)
    arithmetic = np.zeros((joint.gap.K, len(nodes) - 2))

    @cache
    def window_mass(m, base):
        return math.log(base) * float(f.f(m / N)) / N

    for k, side, m, n, base, other_base in prime_pairs(N, prime, powers):
        u = n / N
        weight = side * window_mass(m, base) * math.log(other_base) * math.sqrt(u)
        for node, fraction in joint.L2.pweights(nodes, dof, u):
            arithmetic[k - 1, node] += weight * fraction
    model = np.array([rows[BUMP_2] for rows in joint.model_loads_by_shift(N, nodes)])
    stiffness, _ = joint.L2.build_Mg(nodes, N, alpha, beta)
    scale = math.sqrt(joint.RF.norm_formula(f, N, alpha, beta)) * joint.L2.S_sing(N)
    return arithmetic, model, stiffness, scale


def scan_point(N, prime, powers, fine):
    arithmetic, model, stiffness, scale = fixed_bump_problem(N, prime, powers, fine)
    first = arithmetic[0] + model[0]
    rest = sum(arithmetic[1:]) + sum(model[1:])
    loads = np.array([first, rest, first + rest])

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
    parser.add_argument("--from-j", type=int, default=0)
    parser.add_argument("--doublings", type=int, default=9)
    parser.add_argument("--fine", type=int, choices=(4001, 8001), default=4001)
    parser.add_argument("--output", type=Path, default=joint.DATA / "bump2_reverse_triangle.csv")
    args = parser.parse_args()
    if not 0 <= args.from_j <= args.doublings:
        parser.error("require 0 <= --from-j <= --doublings")
    sieve_end = sieve_limit(joint.gap.DOUBLING_BASE * 2**args.doublings)
    print(f"Preparing prime and prime-power sieve through {sieve_end:,}", flush=True)
    prime, powers = sieve(sieve_end)
    rows = []
    for j in range(args.from_j, args.doublings + 1):
        N = joint.gap.DOUBLING_BASE * 2**j
        row = {"j": j, **scan_point(N, prime, powers, args.fine)}
        rows.append(row)
        print(f"j={j} N={N} q1={row['q1']:.9e} q2:8={row['q2_to_8']:.9e} "
              f"difference={row['q1_minus_q2_to_8']:+.9e} q_full={row['q_full']:.9e}",
              flush=True)
    joint.gap.write_csv(args.output, rows, list(rows[0]))


if __name__ == "__main__":
    main()
