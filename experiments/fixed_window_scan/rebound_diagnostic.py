#!/usr/bin/env python3
"""Attribute the frozen-window gap-score rebounds to gaps and shift masses."""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import numpy as np

import gap_lower_bound as gap

DATA = Path(__file__).resolve().parent / "data"
LAST_J = 7
GAPS = [(0.5, 0.9)] + [(k + 0.1, k + 0.9) for k in range(1, 8)] + [(8.1, 8.2)]


def residual(ar, md, weights):
    design = np.column_stack([np.ones(len(md)), md])
    root_weight = np.sqrt(weights)
    coef = np.linalg.lstsq(root_weight[:, None] * design, root_weight * ar, rcond=None)[0]
    return ar - design @ coef, coef


def sample(N, Lam):
    al, be = 1 / math.log(N), 0.125
    nodes = gap.L2.make_psi_nodes(gap.S.AG, gap.B, list(range(1, gap.K+1)),
                                 fine=4001, coarse=161, half=gap.S.BF+1e-4)
    dof = gap.L2.dof_map(nodes)
    ar = np.array(gap.S.rows_arithmetic(N, nodes, dof, Lam, gap.K))
    md = np.array(gap.S.rows_model(N, nodes, dof, gap.K))
    group_ar = ar.sum(axis=1)
    prefix_ar = np.r_[0.0, np.cumsum(group_ar)]
    prefix_md = np.r_[0.0, np.cumsum(md.sum(axis=1))]
    scale = 2 * math.pi / (gap.RF.norm_formula(gap.S.FixedF(N), N, al, be)
                           * gap.L2.S_sing(N)**2)
    weights = np.array([gap.gap_weight(lo, hi, N, al, be) for lo, hi in GAPS])
    gap_res, coef = residual(prefix_ar, prefix_md, weights)
    energy = scale * weights * gap_res**2

    stiffness, _ = gap.L2.build_Mg(nodes, N, al, be)
    edge_conductances = np.r_[stiffness[0, 0] + stiffness[1, 0], -stiffness[1, :-1],
                              stiffness[0, -1] + stiffness[1, -2]]
    # The FEM energy includes 1/(2*pi), so compensate when applying scale.
    resistance = 1 / (2 * math.pi * edge_conductances)
    full_ar = np.r_[0.0, np.cumsum(ar.sum(axis=0))]
    full_md = np.r_[0.0, np.cumsum(md.sum(axis=0))]
    full_res, _ = residual(full_ar, full_md, resistance)
    q_fe = math.sqrt(scale * (resistance @ full_res**2))
    return dict(N=N, ar=prefix_ar, md=prefix_md, group_ar=group_ar, scale=scale,
                weights=weights, energy=energy, coef=coef,
                q_gap=math.sqrt(energy.sum()), q_fe=q_fe)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=DATA)
    args = parser.parse_args()
    with (DATA / "gap_lower_bound.csv").open(newline="", encoding="utf-8") as stream:
        calibration = {int(r["N"]): r for r in csv.DictReader(stream)}
    with (DATA / "gap_doubling.csv").open(newline="", encoding="utf-8") as stream:
        doubling = {int(r["j"]): r for r in csv.DictReader(stream)}
    Lam = gap.L2.sieve_Lambda(int(gap.B * gap.DOUBLING_BASE * 2**LAST_J) + 10)
    control = [sample(N, Lam) for N in calibration]
    for row in control:
        ref = calibration[row["N"]]
        for col in ("q_gap", "q_fe"):
            assert math.isclose(row[col], float(ref[col]), rel_tol=5e-8), (col, row, ref)
    by_N = {row["N"]: row for row in control}
    samples = []
    for j in range(LAST_J+1):
        N = int(doubling[j]["N"])
        row = by_N[N] if N in by_N else sample(N, Lam)
        assert math.isclose(row["q_gap"], float(doubling[j]["q_gap"]), rel_tol=5e-10), row
        samples.append(row)
        print(j, N, row["q_gap"], row["q_fe"], row["q_gap"]/row["q_fe"], flush=True)

    gap_rows = []
    summary = []
    shift_rows = []
    for j, row in enumerate(samples):
        summary.append(dict(j=j, N=row["N"], q_gap=row["q_gap"], q_fe=row["q_fe"],
                            fraction=row["q_gap"]/row["q_fe"], a=row["coef"][0], b=row["coef"][1]))
        for k, (lo, hi) in enumerate(GAPS):
            gap_rows.append(dict(j=j, N=row["N"], k=k, lo=lo, hi=hi, Far=row["ar"][k],
                                 Fmd=row["md"][k], weight=row["weights"][k], q_gap_sq_term=row["energy"][k]))
        if j not in (3, 5, 7):
            continue
        old = samples[j-1]
        np.testing.assert_allclose(old["md"], row["md"], rtol=0, atol=1e-18)
        # Average the exact arithmetic differences in the two metrics.
        group_contrib = np.zeros(gap.K)
        for metric in (old, row):
            r_old, _ = residual(old["ar"], old["md"], metric["weights"])
            r_new, _ = residual(row["ar"], old["md"], metric["weights"])
            tail = np.cumsum((metric["weights"] * (r_old + r_new))[::-1])[::-1][1:]
            group_contrib += 0.5 * metric["scale"] * tail * (row["group_ar"] - old["group_ar"])
        delta = row["q_gap"]**2 - old["q_gap"]**2
        phase = dict(j=j, delta=delta, source_delta=group_contrib.sum(),
                     metric_delta=delta-group_contrib.sum())
        print("decomposition", phase, flush=True)
        print("gap delta", row["energy"]-old["energy"], flush=True)
        print("shift delta", group_contrib, flush=True)
        for k, value in enumerate(group_contrib, start=1):
            shift_rows.append(dict(j=j, k=k, delta_q_gap_sq_source=value, **{
                key: phase[key] for key in ("delta","source_delta","metric_delta")}))
    for name, rows in (
        ("rebound_fixed_window.csv", summary),
        ("rebound_by_gap.csv", gap_rows),
        ("rebound_shifts.csv", shift_rows),
    ):
        gap.write_csv(args.output_dir / name, rows, list(rows[0]))


if __name__ == "__main__":
    main()
