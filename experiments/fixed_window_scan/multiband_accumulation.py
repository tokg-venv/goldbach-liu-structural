#!/usr/bin/env python3
"""Multi-band cumulative-source lower bound.

Fixed fitted five-bump f.  For each scale band [K,2K), K=1,2,4,...,
compute the exact gap lower bound q_band from the cumulative source masses.
The bands are disjoint in the input variable, so squared scores add.
This is a first numerical implementation of disproof route 3.
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys

import numpy as np
from scipy.integrate import quad

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h7", ROOT / "certify", ROOT / "experiments" / "smooth_window", ROOT / "experiments" / "calibration", ROOT / "experiments" / "fixed_window_scan"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import lib2 as L2  # noqa: E402
import riesz_f as RF  # noqa: E402
import windows as W  # noqa: E402

MODULI = (30030, 60060, 120120, 240240)
KMAX = 128
BF = 0.1
AG = 0.5


class FixedF:
    def __init__(self, N):
        self.N = N

    def f(self, u):
        return W.fitted_f(u)

    def fd(self, u):
        return W.fitted_fd(u)

    def supp_u(self):
        return W.FA, W.FB

    def supp_tau(self, N=None):
        N = self.N if N is None else N
        return -math.log(N * W.FB), -math.log(N * W.FA)

    def V(self, u):
        u = np.asarray(u, dtype=float)
        return np.sqrt(u) * (self.f(u) / 2.0 - u * self.fd(u))


def masses(N):
    al = 1.0 / math.log(N)
    be = 0.125
    limit = int((KMAX + 0.2) * N) + 10
    Lam = L2.sieve_Lambda(limit)
    R = int(math.floor(BF * N))
    fv = W.fitted_f(np.arange(1, R + 1) / N)
    mar = np.zeros(KMAX + 1)
    mmd = np.zeros(KMAX + 1)
    for m in range(2, R + 1):
        if math.gcd(m, N) != 1:
            continue
        lm = Lam[m]
        fm = float(fv[m - 1])
        if lm == 0.0 or fm == 0.0:
            continue
        x = m / N
        for k in range(1, KMAX + 1):
            np_ = k * N + m
            nm = k * N - m
            mar[k] += lm * Lam[np_] * fm * math.sqrt(k + x) / N
            mar[k] -= lm * Lam[nm] * fm * math.sqrt(k - x) / N
    xg, wg = np.polynomial.legendre.leggauss(240)
    xs = 0.5 * (W.FB - W.FA) * xg + 0.5 * (W.FB + W.FA)
    wt = 0.5 * (W.FB - W.FA) * wg
    fw = W.fitted_f(xs)
    for k in range(1, KMAX + 1):
        mmd[k] = -L2.S_sing(k * N) * float(np.sum(
            wt * fw * (np.sqrt(k + xs) - np.sqrt(k - xs))))
    return mar, mmd


def band_score(N, K, mar, mmd, vf2, S, al, be):
    # K=0 is the initial zero-prefix band [0.5,1); its only gap is [0.5,0.9].
    gaps = []
    if K == 0:
        gaps.append((AG, 1.0 - BF, 0))
    else:
        for k in range(K, 2 * K):
            lo = k + BF
            hi = (k + 1) - BF
            if hi > lo:
                gaps.append((lo, hi, k))
    rows = []
    rhs = []
    for lo, hi, k in gaps:
        Far = float(np.sum(mar[:k + 1]))
        Fmd = float(np.sum(mmd[:k + 1]))
        # analytic integral of 1/W_N over [lo,hi]
        wt = sum(N**(-2 * p) * (lo**(-2 - 2 * p) - hi**(-2 - 2 * p)) / (2 + 2 * p)
                 for p in (al, be))
        rows.append(math.sqrt(wt) * np.array([1.0, Fmd]))
        rhs.append(math.sqrt(wt) * Far)
    A = np.vstack(rows)
    y = np.array(rhs)
    coef = np.linalg.lstsq(A, y, rcond=None)[0]
    resid = float(np.sum((A @ coef - y) ** 2))
    return 2.0 * math.pi * resid / (vf2 * S * S), coef, len(gaps)


def run(N):
    al = 1.0 / math.log(N)
    be = 0.125
    mar, mmd = masses(N)
    vf2 = RF.norm_formula(FixedF(N), N, al, be)
    S = L2.S_sing(N)
    bands = []
    total = 0.0
    # F_k is the normalized cumulative arithmetic-minus-model mass.
    F = np.cumsum(mar + mmd) / S
    handoff_total = 0.0
    for K in (0, 1, 2, 4, 8, 16, 32, 64):
        q2, coef, ng = band_score(N, K, mar, mmd, vf2, S, al, be)
        # Handoff-style uncentered diagnostic: (1/K) sum |F_k/k|^2.
        # The initial K=0 band is excluded from this diagnostic.
        if K == 0:
            handoff_band = 0.0
        else:
            handoff_band = float(np.mean([(F[k] / k) ** 2 for k in range(K, 2 * K)]))
        handoff_total += handoff_band
        bands.append({"K": K, "q2": q2, "q": math.sqrt(max(q2, 0.0)), "gaps": ng,
                      "a": float(coef[0]), "b": float(coef[1]),
                      "handoff_band": handoff_band})
        total += q2
    return {"N": N, "KMAX": KMAX, "q_multiband": math.sqrt(total),
            "q2_multiband": total, "handoff_M": handoff_total, "bands": bands,
            "mar": mar.tolist(), "mmd": mmd.tolist()}


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    out = []
    for N in MODULI:
        r = run(N)
        out.append(r)
        print("N=%d q_multiband=%.8e handoff_M=%.8e bands=%s" % (
            N, r["q_multiband"], r["handoff_M"],
            " ".join("%.2e" % b["q"] for b in r["bands"])), flush=True)
    with (data / "multiband_accumulation.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["N", "K", "q_band", "q2_band", "gaps", "a", "b", "handoff_band"])
        for r in out:
            for b in r["bands"]:
                w.writerow([r["N"], b["K"], b["q"], b["q2"], b["gaps"], b["a"], b["b"], b["handoff_band"]])
    with (data / "multiband_accumulation.json").open("w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("wrote multiband_accumulation.csv")


if __name__ == "__main__":
    main()
