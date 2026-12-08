#!/usr/bin/env python3
"""High-T low-rank P scan with controlled Hurwitz prefix and Riesz panels.

Baseline: commit 56cfb0b.

For N=194, alpha=0.06, beta=1/8, dt=0.0125, compute the P block only.
The default Hurwitz prefix 64 is not accurate at t=640; here the same P_T is
evaluated with prefix 384 and 768, and the Riesz vector quadrature is checked at
400 versus 1600 panels.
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
TS = (320.0, 480.0, 640.0)
PREFIXES = (384, 768)
THETA = -2.920754424681425e-06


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


def p_block_at(vf, vg, T, dt, prefix):
    s, ts, M = H6.make_grid(ALPHA, BETA, T, dt)
    g, phiN = H6.g_chi_mat(N, s, hurwitz_prefix=prefix)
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
    rows = []
    for T in TS:
        s, ts, M = H6.make_grid(ALPHA, BETA, T, DT)
        # T>=320 needs the higher panel count; 400 is retained only for the
        # T=640 stability comparison below.
        vf = H6.riesz_vec(F, N, ALPHA, BETA, ts, npanel=1600)
        vg = H6.riesz_vec(G, N, ALPHA, BETA, ts, npanel=1600)
        nfT = finite_norm2(vf, DT)
        ngT = finite_norm2(vg, DT)
        vals = {}
        for pref in PREFIXES:
            P = p_block_at(vf, vg, T, DT, pref)
            vals[pref] = P
            rows.append({
                "N": N,
                "T": T,
                "dt": DT,
                "riesz_npanel": 1600,
                "hurwitz_prefix": pref,
                "f_norm_retention": nfT / nf2,
                "g_norm_retention": ngT / ng2,
                "P": P.real,
                "P_imag": P.imag,
                "Theta_P": THETA,
                "P_minus_Theta": (P - THETA).real,
            })
        print(
            "T=%g panels=1600 p384=%.12e p768=%.12e diff=%.3e P-Theta(768)=%.3e g_ret=%.6f"
            % (T, vals[384].real, vals[768].real, (vals[768] - vals[384]).real,
               (vals[768] - THETA).real, ngT / ng2),
            flush=True,
        )

    # T=640 panel-count check at the trusted prefix.
    T = 640.0
    s, ts, M = H6.make_grid(ALPHA, BETA, T, DT)
    panel_results = {}
    for npanel in (400, 1600):
        vf = H6.riesz_vec(F, N, ALPHA, BETA, ts, npanel=npanel)
        vg = H6.riesz_vec(G, N, ALPHA, BETA, ts, npanel=npanel)
        P = p_block_at(vf, vg, T, DT, 768)
        panel_results[npanel] = P
        rows.append({
            "N": N,
            "T": T,
            "dt": DT,
            "riesz_npanel": npanel,
            "hurwitz_prefix": 768,
            "f_norm_retention": finite_norm2(vf, DT) / nf2,
            "g_norm_retention": finite_norm2(vg, DT) / ng2,
            "P": P.real,
            "P_imag": P.imag,
            "Theta_P": THETA,
            "P_minus_Theta": (P - THETA).real,
        })
    print("T=640 panel check: P400=%.12e P1600=%.12e diff=%.3e" % (
        panel_results[400].real, panel_results[1600].real,
        (panel_results[1600] - panel_results[400]).real), flush=True)

    with (data / "high_t_p_scan.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    with (data / "high_t_p_summary.json").open("w", encoding="utf-8") as f:
        json.dump({
            "baseline": "56cfb0b",
            "N": N,
            "alpha": ALPHA,
            "beta": BETA,
            "dt": DT,
            "TS": TS,
            "prefixes": PREFIXES,
            "Theta_P": THETA,
            "note": "P block only; no dense_M and no D/K",
        }, f, indent=2)
    print("wrote high_t_p_scan.csv")


if __name__ == "__main__":
    main()
