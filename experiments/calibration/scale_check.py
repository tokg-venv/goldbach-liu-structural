#!/usr/bin/env python3
"""Finite-T Riesz norm retention and low-rank P-block check.

Baseline: commit 5aa1a77.

For the precise calibration windows in windows.py, compare finite-grid squared
norms with the full Riesz norm, then compute the P block directly from the 48
odd characters and compare with Theta_P.

This script does not build T_N or use dense_M.
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h6", ROOT / "certify", ROOT / "experiments" / "smooth_window", ROOT / "experiments" / "calibration"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import lib as H6  # noqa: E402
import windows as W  # noqa: E402

N = 194
ALPHA = 0.06
BETA = 0.125
DT = 0.0125
TS = (20.0, 40.0, 80.0, 160.0, 320.0, 640.0)


class Prof:
    def __init__(self, f, fd, a, b, N):
        self._f, self._fd, self.a, self.b, self.N = f, fd, a, b, N

    def f(self, u):
        return self._f(u)

    def fd(self, u):
        return self._fd(u)

    def V(self, u):
        u = np.asarray(u, dtype=float)
        return np.sqrt(u) * (self._f(u) / 2.0 - u * self._fd(u))

    def supp_tau(self, N=None):
        N = self.N if N is None else N
        return -math.log(N * self.b), -math.log(N * self.a)


def finite_norm2(v, dt):
    return float(dt * np.sum(np.abs(v) ** 2))


def p_block(vf, vg, dt):
    s, ts, M = H6.make_grid(ALPHA, BETA, 40.0, dt)
    # make_grid is only used for the symbol grid; derive it from the actual ts.
    raise RuntimeError("replaced by p_block_at")


def p_block_at(vf, vg, T, dt):
    s, ts, M = H6.make_grid(ALPHA, BETA, T, dt)
    g, phiN = H6.g_chi_mat(N, s)
    d = 1.0 / (1.0 + s)
    B = g * d[:, None]
    X = B.T @ np.conj(vf.ravel())
    Y = B.conj().T @ vg.ravel()
    Pq = (2.0 / phiN) * np.sum(X * Y)
    return (dt * dt) * Pq


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    F = Prof(W.fitted_f, W.fitted_fd, W.FA, W.FB, N)
    G = Prof(W.g, W.gd, W.GA, W.GB, N)
    nf2 = H6.norm_tau(F, N, ALPHA, BETA)
    ng2 = H6.norm_tau(G, N, ALPHA, BETA)
    gvals = W.g(np.array([191.0 / N, 181.0 / N]))
    theta = 0.00018751783893 * float(gvals[0]) + 0.00001036076345 * float(gvals[1])
    rows = []
    for T in TS:
        s, ts, M = H6.make_grid(ALPHA, BETA, T, DT)
        vf = H6.riesz_vec(F, N, ALPHA, BETA, ts)
        vg = H6.riesz_vec(G, N, ALPHA, BETA, ts)
        nfT = finite_norm2(vf, DT)
        ngT = finite_norm2(vg, DT)
        P = p_block_at(vf, vg, T, DT)
        rows.append({
            "N": N,
            "T": T,
            "dt": DT,
            "f_norm_retention": nfT / nf2,
            "g_norm_retention": ngT / ng2,
            "P": P.real,
            "P_imag": P.imag,
            "Theta_P": theta,
            "P_minus_Theta": (P - theta).real,
            "P_minus_Theta_imag": (P - theta).imag,
        })
        print("T=%g f_ret=%.8f g_ret=%.8f P=%.12e P-Theta=%.12e" % (
            T, nfT / nf2, ngT / ng2, P.real, (P - theta).real), flush=True)

    # One dt-halving check at fixed T=40.
    T = 40.0
    for dt2 in (0.00625,):
        s, ts, M = H6.make_grid(ALPHA, BETA, T, dt2)
        vf = H6.riesz_vec(F, N, ALPHA, BETA, ts)
        vg = H6.riesz_vec(G, N, ALPHA, BETA, ts)
        nfT = finite_norm2(vf, dt2)
        ngT = finite_norm2(vg, dt2)
        P = p_block_at(vf, vg, T, dt2)
        rows.append({
            "N": N,
            "T": T,
            "dt": dt2,
            "f_norm_retention": nfT / nf2,
            "g_norm_retention": ngT / ng2,
            "P": P.real,
            "P_imag": P.imag,
            "Theta_P": theta,
            "P_minus_Theta": (P - theta).real,
            "P_minus_Theta_imag": (P - theta).imag,
        })
        print("T=%g dt=%g f_ret=%.8f g_ret=%.8f P-Theta=%.12e" % (
            T, dt2, nfT / nf2, ngT / ng2, (P - theta).real), flush=True)

    with (data / "scale_check.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    summary = {
        "baseline": "5aa1a77",
        "N": N,
        "alpha": ALPHA,
        "beta": BETA,
        "dt": DT,
        "g_coefficient": W.g_coefficient(),
        "J_f_g": W.Jfun(W.fitted_f, W.g),
        "norm_f_sq": nf2,
        "norm_g_sq": ng2,
        "Theta_P": theta,
        "g_at_191": float(gvals[0]),
        "g_at_181": float(gvals[1]),
    }
    with (data / "scale_summary.json").open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print("wrote scale_check.csv and scale_summary.json")


if __name__ == "__main__":
    main()
