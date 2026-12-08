#!/usr/bin/env python3
"""Compute the normalized Green lower bound on gaps between source supports."""
from __future__ import annotations

import argparse
import csv
import json
import math
import pathlib
import sys

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h7", ROOT / "certify", ROOT / "experiments" / "smooth_window", ROOT / "experiments" / "calibration", ROOT / "experiments" / "fixed_window_scan"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import b82_scan as S  # noqa: E402
import lib2 as L2  # noqa: E402
import riesz_f as RF  # noqa: E402

MODULI = (30030, 60060, 40022, 100002)
DOUBLING_BASE = 30030
K = 8
B = S.B


def gap_weight(lo, hi, N, al, be):
    # 1/W_N(u) = sum_p N^(-2p) u^(-3-2p), for p = alpha, beta.
    return sum(
        N**(-2*p) * (lo**(-2-2*p) - hi**(-2-2*p)) / (2+2*p)
        for p in (al, be)
    )


def run(N, Lam=None):
    al = 1.0 / math.log(N)
    be = 0.125
    half = S.BF + 1e-4
    coarse = max(161, int(round(4 * (B - S.AG))))
    un = L2.make_psi_nodes(S.AG, B, list(range(1, K + 1)), fine=4001, coarse=coarse, half=half)
    dof = L2.dof_map(un)
    if Lam is None:
        Lam = L2.sieve_Lambda(int(B * N) + 10)
    Carg = S.rows_arithmetic(N, un, dof, Lam, K)
    Cmdg = S.rows_model(N, un, dof, K)
    ones = np.ones(len(un) - 2)
    mar = np.array([float(Carg[k] @ ones) for k in range(K)])
    mmd = np.array([float(Cmdg[k] @ ones) for k in range(K)])
    # Both cumulative masses vanish on the first gap. Its weight still
    # contributes a squared-intercept term to the least-squares fit.
    gaps = [(S.AG, 1 - S.BF, 0)]
    gaps.extend((k + S.BF, (k + 1) - S.BF, k) for k in range(1, K))
    gaps.append((K + S.BF, B, K))
    rows = []
    rhs = []
    gap_info = []
    for lo, hi, k in gaps:
        Far = float(np.sum(mar[:k]))
        Fmd = float(np.sum(mmd[:k]))
        wt = gap_weight(lo, hi, N, al, be)
        rows.append(np.sqrt(wt) * np.array([1.0, Fmd]))
        rhs.append(np.sqrt(wt) * Far)
        gap_info.append({"left": lo, "right": hi, "k": k, "Far": Far, "Fmd": Fmd, "weight": wt})
    A = np.vstack(rows)
    y = np.array(rhs)
    coef = np.linalg.lstsq(A, y, rcond=None)[0]
    resid = float(np.sum((A @ coef - y) ** 2))
    vf2 = RF.norm_formula(S.FixedF(N), N, al, be)
    Sser = L2.S_sing(N)
    q_gap_sq = 2.0 * math.pi * resid / (vf2 * Sser * Sser)
    return {
        "N": N,
        "q_gap": math.sqrt(q_gap_sq),
        "q_gap_sq": q_gap_sq,
        "a": float(coef[0]),
        "b": float(coef[1]),
        "residual": resid,
        "gaps": gap_info,
        "mar": mar.tolist(),
        "mmd": mmd.tolist(),
    }


def write_csv(path, rows, fields):
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=fields, extrasaction="ignore", lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)


def calibrate(data):
    with (data / "b82_scan.csv").open(newline="", encoding="utf-8") as f:
        qfe = {int(r["N"]): float(r["Q_over_S"]) for r in csv.DictReader(f)}
    out = []
    for N in MODULI:
        r = run(N)
        r["q_fe"] = qfe[N]
        r["q_gap_over_q_fe"] = r["q_gap"] / qfe[N]
        out.append(r)
        print("N=%d q_gap=%.8e q_fe=%.8e ratio=%.4f" % (
            N, r["q_gap"], r["q_fe"], r["q_gap_over_q_fe"]), flush=True)
    write_csv(
        data / "gap_lower_bound.csv", out,
        ["N", "q_gap", "q_gap_sq", "q_fe", "q_gap_over_q_fe", "a", "b", "residual"],
    )
    with (data / "gap_lower_bound.json").open("w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)


def scan_doublings(data, doublings):
    moduli = [DOUBLING_BASE * 2**j for j in range(doublings + 1)]
    print(f"Preparing Lambda sieve through {int(B * moduli[-1]) + 10:,}", flush=True)
    Lam = L2.sieve_Lambda(int(B * moduli[-1]) + 10)
    out = []
    for j, N in enumerate(moduli):
        row = run(N, Lam)
        row["j"] = j
        out.append(row)
        print(f"j={j} N={N} q_gap={row['q_gap']:.8e}", flush=True)
    write_csv(data / "gap_doubling.csv", out, ["j", "N", "q_gap", "q_gap_sq"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--doublings", type=int, metavar="J",
        help="also scan N = 30030 * 2**j for j from 0 through J",
    )
    args = parser.parse_args()
    if args.doublings is not None and args.doublings < 0:
        parser.error("--doublings must be nonnegative")
    data = pathlib.Path(__file__).resolve().parent / "data"
    calibrate(data)
    if args.doublings is not None:
        scan_doublings(data, args.doublings)


if __name__ == "__main__":
    main()
