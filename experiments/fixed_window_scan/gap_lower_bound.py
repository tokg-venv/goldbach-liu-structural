#!/usr/bin/env python3
"""Provisional gap-only lower bound for q_cont.

Conventions currently used:
  * source functionals act on psi (the P1 variable of build_Mg);
  * F_ar,F_md are cumulative total masses C_k @ 1;
  * gaps are between group supports [k-0.1,k+0.1], plus [8.1,8.2];
  * weight is du/W_fun(u), W_N = lib2.W_fun.

These choices are not yet the same as the supplied 62.1/83.1/54.2/72.9
percentages; the script is kept as a reproducible calibration point.
"""
from __future__ import annotations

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
K = 8
B = S.B


def run(N):
    al = 1.0 / math.log(N)
    be = 0.125
    half = S.BF + 1e-4
    coarse = max(161, int(round(4 * (B - S.AG))))
    un = L2.make_psi_nodes(S.AG, B, list(range(1, K + 1)), fine=4001, coarse=coarse, half=half)
    dof = L2.dof_map(un)
    Lam = L2.sieve_Lambda(int(B * N) + 10)
    Carg = S.rows_arithmetic(N, un, dof, Lam, K)
    Cmdg = S.rows_model(N, un, dof, K)
    ones = np.ones(len(un) - 2)
    mar = np.array([float(Carg[k] @ ones) for k in range(K)])
    mmd = np.array([float(Cmdg[k] @ ones) for k in range(K)])
    gaps = []
    for k in range(1, K):
        lo = k + S.BF
        hi = (k + 1) - S.BF
        if hi > lo:
            gaps.append((lo, hi, k))
    gaps.append((K + S.BF, B, K))
    rows = []
    rhs = []
    gap_info = []
    for lo, hi, k in gaps:
        Far = float(np.sum(mar[:k]))
        Fmd = float(np.sum(mmd[:k]))
        xs = np.linspace(lo, hi, 80)
        wt = float(np.trapezoid(1.0 / L2.W_fun(xs, N, al, be), xs))
        rows.append(np.sqrt(wt) * np.array([1.0, Fmd]))
        rhs.append(np.sqrt(wt) * Far)
        gap_info.append({"left": lo, "right": hi, "k": k, "Far": Far, "Fmd": Fmd, "weight": wt})
    A = np.vstack(rows)
    y = np.array(rhs)
    coef = np.linalg.lstsq(A, y, rcond=None)[0]
    resid = float(np.sum((A @ coef - y) ** 2))
    vf2 = RF.norm_formula(S.FixedF(N), N, al, be)
    Sser = L2.S_sing(N)
    qcont2 = 2.0 * math.pi * resid / (vf2 * Sser * Sser)
    return {
        "N": N,
        "q_cont": math.sqrt(max(qcont2, 0.0)),
        "q_cont_sq": qcont2,
        "a": float(coef[0]),
        "b": float(coef[1]),
        "residual": resid,
        "gaps": gap_info,
        "mar": mar.tolist(),
        "mmd": mmd.tolist(),
    }


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    qfe = {}
    for r in csv.DictReader((data / "b82_scan.csv").open()):
        qfe[int(r["N"])] = float(r["Q_over_S"])
    out = []
    for N in MODULI:
        r = run(N)
        r["q_fe"] = qfe[N]
        r["q_cont_over_q_fe"] = r["q_cont"] / qfe[N]
        out.append(r)
        print("N=%d q_cont=%.8e q_fe=%.8e ratio=%.4f a=%.4e b=%.4e" % (
            N, r["q_cont"], qfe[N], r["q_cont_over_q_fe"], r["a"], r["b"]), flush=True)
    with (data / "gap_lower_bound.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["N", "q_cont", "q_cont_sq", "q_fe", "q_cont_over_q_fe", "a", "b", "residual"])
        for r in out:
            w.writerow([r["N"], r["q_cont"], r["q_cont_sq"], r["q_fe"], r["q_cont_over_q_fe"], r["a"], r["b"], r["residual"]])
    with (data / "gap_lower_bound.json").open("w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("wrote gap_lower_bound.csv")


if __name__ == "__main__":
    main()
