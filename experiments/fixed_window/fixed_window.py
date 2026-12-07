#!/usr/bin/env python3
"""Fixed smooth output window f with Green-optimal input g.

Question: if x_N (the discrete optimal left singular vector) is replaced by one
explicit smooth window f supported in (0,1/2), how much normalized matrix
element survives after optimizing g in (1/2,N) under the zero-model-moment
constraint?

Baseline: commit 781fa82.

Model:
    f(u) = bump_b(N u, M, 2M),  M = N/20,  so supp f = [1/20, 1/10] is fixed.
    g supported in [0.5, 1.0] in u units, i.e. [N/2, N].
    Green optimum from h2/d/opt_g.py (exact identity, zero model moment J=0).

Q is the supremum of |<T v_g, v_f>|/(||v_g|| ||v_f||); Q/S is the requested
normalized matrix element.  The discrete reference s_A is the A=2, u-perp joint
cross-block value in experiments/joint_d_rank/data/joint_d_rank.csv.

This is a numerical computation, not a Lean proof.
"""
from __future__ import annotations

import csv
import json
import math
import os
import pathlib
import sys

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h2" / "d", ROOT / "certify"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import opt_g as OG  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "data"
MODULI = (90014, 90026)
G_INTERVALS = ((0.5, 1.0), (0.5, 1.2), (0.5, 1.89))
T, DT = 20.0, 0.1


def discrete_sA(N: int) -> float:
    path = ROOT / "experiments" / "joint_d_rank" / "data" / "joint_d_rank.csv"
    with path.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if int(row["N"]) == N and row["A"] == "2.0":
                return float(row["s_A"])
    raise RuntimeError(f"no A=2 row for N={N} in {path}")


def main() -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    rows = []
    for N in MODULI:
        alpha = 1.0 / math.log(N)
        beta = 0.125
        M = N / 20.0
        Lam, _ = OG.sieve_Lambda(int(1.2 * N) + 10)
        S = OG.S_sing(N)
        sA = discrete_sA(N)
        for g_lo, g_hi in G_INTERVALS:
            # f fixed: bump_b(N u, N/20, N/10); vary only the g support.
            o = OG.q_opt(N, M, alpha, beta, g_lo, g_hi, Lam)
            row = {
                "N": N,
                "S": S,
                "Q": o["Q"],
                "Q_over_S": o["Q"] / S,
                "s_A_discrete": sA,
                "Q_over_S_over_s_A": (o["Q"] / S) / sA,
                "natoms": o["natoms"],
                "nf": o["nf"],
                "f_support": "[1/20,1/10]",
                "g_support": "[%g,%g]" % (g_lo, g_hi),
                "model_moment": "J=0 (Green constraint)",
                "T": T,
                "dt": DT,
            }
            rows.append(row)
            print(
                "N=%d g=[%g,%g] Q/S=%.6g ratio=%.4g natoms=%d"
                % (N, g_lo, g_hi, row["Q_over_S"], row["Q_over_S_over_s_A"], row["natoms"]),
                flush=True,
            )

    csv_path = DATA / "fixed_window.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    summary = {
        "baseline": "781fa82",
        "question": "fixed smooth output f supported in (0,1/2), Green-optimal g in (1/2,N), zero model moment",
        "model": {
            "f": "bump_b(Nu, N/20, N/10); support [1/20,1/10]",
            "g": "support [1/2,1] in u units ([N/2,N] physical)",
            "T": T,
            "dt": DT,
            "alpha": "1/log N",
            "beta": 0.125,
            "normalization": "Q = sup |<T v_g,v_f>|/(||v_g|| ||v_f||); ratio = (Q/S)/s_A",
        },
        "rows": rows,
    }
    json_path = DATA / "summary.json"
    with json_path.open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"wrote {csv_path} and {json_path}")


if __name__ == "__main__":
    main()
