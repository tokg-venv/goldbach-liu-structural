#!/usr/bin/env python3
"""Optimize the five-bump output window against the full B=8.2 input interval."""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, solveh_banded

import gap_lower_bound as gap

S = gap.S
L2 = gap.L2
RF = gap.RF
SUPPORTS = S.W.FIT_SUPPORTS
FROZEN = S.W.FIT_COEFFS
DATA = Path(__file__).resolve().parent / "data"


def basis_values(u):
    return np.array([RF.bump_b(u, a, b) for a, b in SUPPORTS])


class BumpWindow(S.FixedF):
    """Use the same norm quadrature interval as for the frozen combination."""

    def __init__(self, N, support):
        super().__init__(N)
        self.support = support

    def f(self, u):
        return RF.bump_b(u, *self.support)

    def fd(self, u):
        return RF.bump_bd(u, *self.support)


def model_loads_by_shift(N, nodes):
    """Yield the signed model loads integrated against each P1 hat."""
    points, weights = np.polynomial.legendre.leggauss(8)
    points = (points + 1) / 2
    weights = weights / 2
    for k in range(1, gap.K + 1):
        rows = np.zeros((len(SUPPORTS), len(nodes)))
        series = L2.S_sing(k * N)
        for side in (1, -1):
            support = sorted((k + side * S.W.FA, k + side * S.W.FB))
            left = np.maximum(nodes[:-1], support[0])
            right = np.minimum(nodes[1:], support[1])
            edge = np.flatnonzero(right > left)
            width = (right - left)[edge, None]
            u = left[edge, None] + width * points
            right_hat = (u - nodes[edge, None]) / (nodes[edge + 1] - nodes[edge])[:, None]
            values = (-side * series) * basis_values(side * (u - k)) * np.sqrt(u)
            mass = values * width * weights
            rows[:, edge] += np.sum(mass * (1 - right_hat), axis=-1)
            rows[:, edge + 1] += np.sum(mass * right_hat, axis=-1)
        yield rows[:, 1:-1]


def model_loads(N, nodes):
    return sum(model_loads_by_shift(N, nodes))


def input_nodes(fine=4001):
    return L2.make_psi_nodes(
        S.AG, S.B, list(range(1, gap.K + 1)), fine=fine, coarse=161, half=S.BF + 1e-4,
    )


def output_norms_squared(N, alpha, beta):
    # The basis functions have disjoint interiors, so the output Gram is diagonal.
    return np.array([
        RF.norm_formula(BumpWindow(N, support), N, alpha, beta) for support in SUPPORTS
    ])


def optimal_output(gram, output_norm_sq):
    eigvals, eigvecs = eigh(gram, np.diag(output_norm_sq))
    coeffs = eigvecs[:, -1]
    if coeffs[np.argmax(np.abs(coeffs))] < 0:
        coeffs = -coeffs
    return float(eigvals[-1]), coeffs


def constrained_score(aa, am, mm):
    return math.sqrt(max(float(aa - am * am / mm), 0.0))


def run(N, Lam, *, fine=4001):
    alpha, beta = 1 / math.log(N), 0.125
    nodes = input_nodes(fine)
    dof = L2.dof_map(nodes)
    ar = sum(S.rows_arithmetic(N, nodes, dof, Lam, gap.K, f=basis_values))
    model = model_loads(N, nodes)
    legacy_model = sum(S.rows_model(N, nodes, dof, gap.K))
    stiffness, _ = L2.build_Mg(nodes, N, alpha, beta)
    frozen_ar = FROZEN @ ar
    frozen_model = FROZEN @ model
    loads = np.vstack([ar + model, frozen_ar, frozen_model, legacy_model])
    inverse_loads = solveh_banded(stiffness, loads.T, lower=True)
    gram = loads @ inverse_loads
    gram = (gram + gram.T) / 2

    output_norm_sq = output_norms_squared(N, alpha, beta)
    frozen_norm_sq = output_norm_sq @ FROZEN**2
    series = L2.S_sing(N)
    size = len(SUPPORTS)
    full_gram = gram[:size, :size]
    eigval, coeffs = optimal_output(full_gram, output_norm_sq)
    q_joint = math.sqrt(eigval) / series
    frozen_scale = math.sqrt(float(frozen_norm_sq)) * series
    frozen_free = math.sqrt(float(FROZEN @ full_gram @ FROZEN)) / frozen_scale
    aa = gram[size, size]
    frozen_constrained = constrained_score(aa, gram[size, size+1], gram[size+1, size+1])
    frozen_fe = constrained_score(aa, gram[size, size+2], gram[size+2, size+2])
    frozen_fe /= frozen_scale
    return {
        "N": N, "q_joint": q_joint, "q_frozen_fe": frozen_fe,
        "q_frozen_free": frozen_free, "q_frozen_constrained": frozen_constrained / frozen_scale,
        "joint_over_frozen_fe": q_joint / frozen_fe,
        "joint_over_frozen_free": q_joint / frozen_free,
        **{f"f{i}": value for i, value in enumerate(coeffs, start=1)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--doublings", type=int, default=9)
    parser.add_argument("--output", type=Path, default=DATA / "joint_output_doubling.csv")
    args = parser.parse_args()
    if args.doublings < 0:
        parser.error("--doublings must be nonnegative")
    moduli = [gap.DOUBLING_BASE * 2**j for j in range(args.doublings + 1)]
    sieve_end = int(S.B * moduli[-1]) + 10
    print(f"Preparing Lambda sieve through {sieve_end:,}", flush=True)
    Lam = L2.sieve_Lambda(sieve_end)
    rows = []
    for j, N in enumerate(moduli):
        row = {"j": j, **run(N, Lam)}
        rows.append(row)
        print(f"j={j} N={N} joint={row['q_joint']:.9e} "
              f"frozen_fe={row['q_frozen_fe']:.9e} frozen_free={row['q_frozen_free']:.9e}", flush=True)
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
