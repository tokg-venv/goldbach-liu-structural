#!/usr/bin/env python3
"""B=8.2 frozen-f scan with per-shift contributions.

Fixed f, single model constraint sum_k S(kN)J_k=0, g support (1/2,8.2).
The moduli 20010,30030,40022,50050,60060,75000,100002 are outside the
fitting pair 90014/90026; 40022 is also the old held-out modulus.  90014 and
90026 are retained only as reference checks.
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h7", ROOT / "certify", ROOT / "experiments" / "smooth_window", ROOT / "experiments" / "calibration"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import lib2 as L2  # noqa: E402
import riesz_f as RF  # noqa: E402
import windows as W  # noqa: E402

B = 8.2
AG = 0.5
BF = 0.1
MODULI = (20010, 30030, 40022, 50050, 60060, 75000, 100002, 90014, 90026)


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


def rows_arithmetic(N, un, dof, Lam, Kmax, *, f=W.fitted_f):
    ng = len(un) - 2
    R = int(math.floor(BF * N))
    bgN = B * N
    agN = AG * N
    Lmax = int(math.floor(B)) + 2
    # Leading axes allow several output windows on the same source grid.
    fvals = f(np.arange(1, R + 1) / N)
    rows = [np.zeros((*fvals.shape[:-1], ng)) for _ in range(Kmax)]
    for m in range(2, R + 1):
        if math.gcd(m, N) != 1:
            continue
        lm = Lam[m]
        if lm == 0.0:
            continue
        fm = fvals[..., m - 1]
        if not np.any(fm):
            continue
        for l in range(1, Lmax + 1):
            n = m + l * N
            if n > bgN:
                break
            if n < agN:
                continue
            ln = Lam[n]
            if ln == 0.0:
                continue
            u = n / N
            gam = lm * ln * fm * math.sqrt(u) / N
            for j, wt in L2.pweights(un, dof, u):
                rows[min(l, Kmax) - 1][..., j] += gam * wt
        for l in range(1, Lmax + 2):
            n = l * N - m
            if n <= 0 or n > bgN:
                continue
            if n < agN:
                continue
            ln = Lam[n]
            if ln == 0.0:
                continue
            u = n / N
            gam = -lm * ln * fm * math.sqrt(u) / N
            for j, wt in L2.pweights(un, dof, u):
                rows[min(l, Kmax) - 1][..., j] += gam * wt
    return rows


def rows_model(N, un, dof, Kmax, ngl=240):
    ng = len(un) - 2
    rows = [np.zeros(ng) for _ in range(Kmax)]
    xg, wg = np.polynomial.legendre.leggauss(ngl)
    w = 0.5 * (W.FB - W.FA) * xg + 0.5 * (W.FB + W.FA)
    wt = 0.5 * (W.FB - W.FA) * wg
    fw = W.fitted_f(w)
    for k in range(1, Kmax + 1):
        coef = -L2.S_sing(k * N)
        for q in range(ngl):
            base = coef * wt[q] * float(fw[q])
            for u, sgn in ((k + float(w[q]), 1.0), (k - float(w[q]), -1.0)):
                if u <= AG or u >= B:
                    continue
                v = base * sgn * math.sqrt(u)
                for j, ww in L2.pweights(un, dof, u):
                    rows[k - 1][j] += v * ww
    return rows


def run(N):
    al = 1.0 / math.log(N)
    be = 0.125
    Kmax = int(math.ceil(BF + B - 1e-12)) - 1
    half = BF + 1e-4
    coarse = max(161, int(round(4 * (B - AG))))
    un = L2.make_psi_nodes(AG, B, list(range(1, Kmax + 1)), fine=4001, coarse=coarse, half=half)
    dof = L2.dof_map(un)
    Lam = L2.sieve_Lambda(int(B * N) + 10)
    Carg = rows_arithmetic(N, un, dof, Lam, Kmax)
    Cmdg = rows_model(N, un, dof, Kmax)
    Car = sum(Carg)
    Cmd = sum(Cmdg)
    Mg, _ = L2.build_Mg(un, N, al, be)
    x_tot = L2.band_solve(Mg, Car + Cmd)
    free2 = float((Car + Cmd) @ x_tot)
    x = L2.band_solve(Mg, Car)
    q = L2.band_solve(Mg, Cmd)
    cross = float(Car @ q)
    q2 = float(Cmd @ q)
    con2 = float(Car @ x) - cross * cross / q2 if q2 > 1e-30 else 0.0
    # x is already Mg^{-1} C^T; the constrained primal vector is x - lambda q.
    d_raw = x - (cross / q2) * q if q2 > 1e-30 else x
    dnorm = math.sqrt(max(float(d_raw @ L2.band_mv(Mg, d_raw)), 0.0))
    d = d_raw / dnorm if dnorm else d_raw
    vf2 = RF.norm_formula(FixedF(N), N, al, be)
    S = L2.S_sing(N)
    denom = math.sqrt(vf2) * dnorm * S
    contrib = [float((Carg[k] + Cmdg[k]) @ d_raw) / denom for k in range(Kmax)]
    return {
        "N": N,
        "B": B,
        "Kmax": Kmax,
        "ng": len(un) - 2,
        "free_over_S": math.sqrt(max(free2, 0.0) / vf2) / S,
        "Q_over_S": math.sqrt(max(con2, 0.0) / vf2) / S,
        **{"c%d" % (k + 1): contrib[k] for k in range(Kmax)},
        "sum_contrib": sum(contrib),
    }


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    rows = []
    for N in MODULI:
        r = run(N)
        rows.append(r)
        print("N=%d Kmax=%d ng=%d free=%.8e Q=%.8e sumc=%.8e" % (
            N, r["Kmax"], r["ng"], r["free_over_S"], r["Q_over_S"], r["sum_contrib"]), flush=True)
        print("   " + " ".join("c%d=%.3e" % (k + 1, r["c%d" % (k + 1)]) for k in range(r["Kmax"])), flush=True)
    fields = ["N", "B", "Kmax", "ng", "free_over_S", "Q_over_S"] + ["c%d" % k for k in range(1, 9)] + ["sum_contrib"]
    for r in rows:
        for k in range(1, 9):
            r.setdefault("c%d" % k, 0.0)
    with (data / "b82_scan.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader(); w.writerows(rows)
    with (data / "b82_scan.json").open("w", encoding="utf-8") as f:
        json.dump({"baseline": "a26775b", "B": B, "MODULI": MODULI,
                   "note": "frozen f, single K constraint, per-shift signed contributions"}, f, indent=2)
    print("wrote b82_scan.csv")


if __name__ == "__main__":
    main()
