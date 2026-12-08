#!/usr/bin/env python3
"""Shift Gram matrix and pre/post K-projection cross terms.

N=30030,60060,40022; frozen f, B=8.2, single model constraint.
For the eight shift groups:
  c_k    : signed group contribution at the K-eliminated optimum
  A_k    : int H dmu_k
  B_k    : int (H(B)-H) dmu_k
  cross_pre/corr/post: sum_{i<j} of the full Gram entries before projection,
                       the projection correction, and after projection.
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
B = S.B
K = 8


def build(N):
    al = 1.0 / math.log(N)
    be = 0.125
    half = S.BF + 1e-4
    coarse = max(161, int(round(4 * (B - S.AG))))
    un = L2.make_psi_nodes(S.AG, B, list(range(1, K + 1)), fine=4001, coarse=coarse, half=half)
    dof = L2.dof_map(un)
    Lam = L2.sieve_Lambda(int(B * N) + 10)
    Carg = S.rows_arithmetic(N, un, dof, Lam, K)
    Cmdg = S.rows_model(N, un, dof, K)
    return al, be, un, dof, Carg, Cmdg


def H_table(N, al, be, un, dof):
    # H(x) = int_{1/2}^x W_N(t)^-1 dt, with W_N from lib2.W_fun.
    xs = np.linspace(S.AG, B, 200001)
    ws = 1.0 / L2.W_fun(xs, N, al, be)
    Hd = np.concatenate([[0.0], np.cumsum((ws[:-1] + ws[1:]) / 2.0 * np.diff(xs))])
    HB = float(Hd[-1])
    hcoef = np.zeros(len(un) - 2)
    hbcoef = np.zeros_like(hcoef)
    for i in range(1, len(un) - 1):
        hi = float(np.interp(un[i], xs, Hd))
        hcoef[dof[i]] = hi
        hbcoef[dof[i]] = HB - hi
    return hcoef, hbcoef, HB, hcoef + hbcoef


def run(N):
    al, be, un, dof, Carg, Cmdg = build(N)
    Car = sum(Carg)
    Cmd = sum(Cmdg)
    Mg, _ = L2.build_Mg(un, N, al, be)
    V = np.column_stack([L2.band_solve(Mg, Carg[k] + Cmdg[k]) for k in range(K)])
    G0 = V.T @ L2.band_mv(Mg, V)
    vcmd = L2.band_solve(Mg, Cmd)
    qn = float(Cmd @ vcmd)
    R = []
    lam = []
    for k in range(K):
        lk = float(Cmd @ V[:, k]) / qn
        lam.append(lk)
        R.append(V[:, k] - lk * vcmd)
    R = np.column_stack(R)
    G = R.T @ L2.band_mv(Mg, R)
    vf2 = RF.norm_formula(S.FixedF(N), N, al, be)
    Sser = L2.S_sing(N)
    q = math.sqrt(float(np.sum(G)) / vf2) / Sser
    q0 = math.sqrt(float(np.sum(G0)) / vf2) / Sser
    cross0 = float(np.sum(G0) - np.trace(G0))
    cross = float(np.sum(G) - np.trace(G))
    hcoef, hbcoef, HB, _ = H_table(N, al, be, un, dof)
    A = np.array([float((Carg[k] + Cmdg[k]) @ hcoef) for k in range(K)])
    Bm = np.array([float((Carg[k] + Cmdg[k]) @ hbcoef) for k in range(K)])
    formula = sum(float(A[i] * Bm[j]) / HB for i in range(K) for j in range(i + 1, K))
    # Pair correlation between the analytic formula and the numerical G0 upper triangle.
    pred = np.array([[A[i] * Bm[j] / HB for j in range(K)] for i in range(K)])
    iu = np.triu_indices(K, 1)
    x = pred[iu]
    y = G0[iu].real
    corr = float(np.corrcoef(x, y)[0, 1]) if np.std(x) > 0 and np.std(y) > 0 else float("nan")
    scale = float(np.dot(x, y) / np.dot(x, x)) if np.dot(x, x) else float("nan")
    c = np.array([float((Carg[k] + Cmdg[k]) @ (V[:, k] - 0)) for k in range(K)])
    # c_k at the normalized constrained optimum:
    d = R @ np.ones(K) / math.sqrt(float(np.ones(K) @ G @ np.ones(K)))
    cn = np.array([float((Carg[k] + Cmdg[k]) @ d) / (math.sqrt(vf2) * Sser) for k in range(K)])
    return {
        "N": N,
        "B": B,
        "q": q,
        "q_pre_projection": q0,
        "cross_pre": cross0,
        "cross_post": cross,
        "cross_correction": cross - cross0,
        "cross_fraction_pre": cross0 / (q0 * q0 * vf2 * Sser * Sser),
        "cross_fraction_post": cross / (q * q * vf2 * Sser * Sser),
        "H_B": HB,
        "formula_cross": formula,
        "formula_over_pre": formula / cross0 if cross0 else float("nan"),
        "pair_corr": corr,
        "pair_scale": scale,
        **{"A%d" % (k + 1): A[k] for k in range(K)},
        **{"B%d" % (k + 1): Bm[k] for k in range(K)},
        **{"c%d" % (k + 1): cn[k] for k in range(K)},
        "sum_c": float(np.sum(cn)),
    }


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    rows = []
    for N in MODULI:
        r = run(N)
        rows.append(r)
        print("N=%d q=%.8e cross_post/q2=%.4f pre=%.3e corr=%.3e post=%.3e" % (
            N, r["q"], r["cross_fraction_post"], r["cross_pre"],
            r["cross_correction"], r["cross_post"]), flush=True)
        print(" A " + " ".join("%+.3e" % r["A%d" % (k + 1)] for k in range(K)), flush=True)
        print(" B " + " ".join("%+.3e" % r["B%d" % (k + 1)] for k in range(K)), flush=True)
        print(" c " + " ".join("%+.3e" % r["c%d" % (k + 1)] for k in range(K)), flush=True)
        print(" formula/pre=%.4f corr=%.4f scale=%.4f" % (
            r["formula_over_pre"], r["pair_corr"], r["pair_scale"]), flush=True)
    fields = ["N", "B", "q", "q_pre_projection", "cross_pre", "cross_post", "cross_correction",
              "cross_fraction_pre", "cross_fraction_post", "H_B", "formula_cross", "formula_over_pre",
              "pair_corr", "pair_scale"]
    fields += ["A%d" % k for k in range(1, 9)] + ["B%d" % k for k in range(1, 9)] + ["c%d" % k for k in range(1, 9)] + ["sum_c"]
    with (data / "shift_gram.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader(); w.writerows(rows)
    with (data / "shift_gram.json").open("w", encoding="utf-8") as f:
        json.dump({"baseline": "ed35e1e", "MODULI": MODULI, "B": B,
                   "note": "eight shift groups; pre/post single K-constraint projection"}, f, indent=2)
    print("wrote shift_gram.csv")


if __name__ == "__main__":
    main()
