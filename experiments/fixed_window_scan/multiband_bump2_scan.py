#!/usr/bin/env python3
"""Multi-band cumulative-source scan for the second bump.

Computes the handoff quantity
  M_N = sum_b (1/K_b) sum_{K_b<=k<2K_b} |F_k/k|^2
for the fixed bump2 output window on N=30030*2^j, with F_k the normalized
cumulative arithmetic-minus-model mass.
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h7", ROOT / "certify", ROOT / "experiments" / "fixed_window_scan"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import lib2 as L2  # noqa: E402

BASE = 30030
KMAX = 128
FA, FB = 0.001, 0.01
BANDS = (1, 2, 4, 8, 16, 32, 64)


def bump(t):
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    m = (t > 0.0) & (t < 1.0)
    out[m] = np.exp(4.0 - 1.0 / (t[m] * (1.0 - t[m])))
    return out


def masses(N):
    limit = int((KMAX + 0.2) * N) + 10
    Lam = L2.sieve_Lambda(limit)
    R = int(math.floor(FB * N))
    # f(m/N), m=1..R; the bump is supported in [0.001N,0.01N].
    fv = bump((np.arange(1, R + 1) / N - FA) / (FB - FA))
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
            mar[k] += lm * Lam[k * N + m] * fm * math.sqrt(k + x) / N
            mar[k] -= lm * Lam[k * N - m] * fm * math.sqrt(k - x) / N
    # model mass on the bump support
    xg, wg = np.polynomial.legendre.leggauss(320)
    xs = 0.5 * (FB - FA) * xg + 0.5 * (FB + FA)
    wt = 0.5 * (FB - FA) * wg
    fw = bump(xg * 0.5 + 0.5)
    for k in range(1, KMAX + 1):
        mmd[k] = -L2.S_sing(k * N) * float(np.sum(
            wt * fw * (np.sqrt(k + xs) - np.sqrt(k - xs))))
    return mar, mmd


def run(N):
    mar, mmd = masses(N)
    S = L2.S_sing(N)
    F = np.cumsum(mar + mmd) / S
    bands = {}
    M = 0.0
    for K in BANDS:
        vals = [(F[k] / k) ** 2 for k in range(K, 2 * K)]
        b = float(np.mean(vals))
        bands[K] = b
        M += b
    return {"N": N, "j": round(math.log2(N / BASE)), "M": M,
            "bands": bands, "F": F.tolist()}


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    rows = []
    for j in range(0, 9):
        N = BASE * 2**j
        r = run(N)
        rows.append(r)
        print("j=%d N=%d M=%.6e bands=%s" % (
            j, N, r["M"], " ".join("%.2e" % r["bands"][K] for K in BANDS)), flush=True)
    with (data / "multiband_bump2_scan.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["j", "N", "M"] + ["K%d" % K for K in BANDS])
        for r in rows:
            w.writerow([r["j"], r["N"], r["M"]] + [r["bands"][K] for K in BANDS])
    with (data / "multiband_bump2_scan.json").open("w", encoding="utf-8") as f:
        json.dump(rows, f, indent=2)
    print("wrote multiband_bump2_scan.csv")


if __name__ == "__main__":
    main()
