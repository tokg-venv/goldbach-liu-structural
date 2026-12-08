#!/usr/bin/env python3
"""Free versus K-eliminated Green optimum for the frozen smooth f.

N=40022,90014,90026; g support (1/2,B), B in {1,1.2,1.89,2.2,4.2}.
The arithmetic row is built directly from lambdaSum with the fixed f values;
the model row is the single constraint sum_k S(kN) J_k(f,g)=0.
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

MODULI = (40022, 90014, 90026)
BS = (1.0, 1.2, 1.89, 2.2, 4.2)
AG = 0.5
BF = 0.1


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


def row_arithmetic(N, B, un, dof, Lam):
    ng = len(un) - 2
    row = np.zeros(ng)
    R = int(math.floor(BF * N))
    bgN = B * N
    agN = AG * N
    Lmax = int(math.floor(B)) + 2
    fvals = W.fitted_f(np.arange(1, R + 1) / N)
    for m in range(2, R + 1):
        if math.gcd(m, N) != 1:
            continue
        lm = Lam[m]
        if lm == 0.0:
            continue
        fm = float(fvals[m - 1])
        if fm == 0.0:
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
                row[j] += gam * wt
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
                row[j] += gam * wt
    return row


def row_model(N, B, un, dof, Kmax, ngl=240):
    ng = len(un) - 2
    row = np.zeros(ng)
    # Gauss-Legendre on the fixed f support in physical u.
    xg, wg = np.polynomial.legendre.leggauss(ngl)
    w = 0.5 * (W.FB - W.FA) * xg + 0.5 * (W.FB + W.FA)
    wt = 0.5 * (W.FB - W.FA) * wg
    fw = W.fitted_f(w)
    for k in range(1, Kmax + 1):
        # The quadrature variable is physical u, so the integer-scale 1/N is
        # already absorbed by the change of variables.
        coef = -L2.S_sing(k * N)
        for q in range(ngl):
            base = coef * wt[q] * float(fw[q])
            for u, sgn in ((k + float(w[q]), 1.0), (k - float(w[q]), -1.0)):
                if u <= AG or u >= B:
                    continue
                v = base * sgn * math.sqrt(u)
                for j, ww in L2.pweights(un, dof, u):
                    row[j] += v * ww
    return row


def run_case(N, B):
    al = 1.0 / math.log(N)
    be = 0.125
    Kmax = int(math.ceil(BF + B - 1e-12)) - 1
    ag = AG
    half = BF + 1e-4
    coarse = max(161, int(round(4 * (B - ag))))
    ints = list(range(1, Kmax + 1))
    un = L2.make_psi_nodes(ag, B, ints, fine=4001, coarse=coarse, half=half)
    dof = L2.dof_map(un)
    Lam = L2.sieve_Lambda(int(B * N) + 10)
    Car = row_arithmetic(N, B, un, dof, Lam)
    Cmd = row_model(N, B, un, dof, Kmax)
    Mg, _ = L2.build_Mg(un, N, al, be)
    Ctot = Car + Cmd
    x_tot = L2.band_solve(Mg, Ctot)
    free2 = float(Ctot @ x_tot)
    x = L2.band_solve(Mg, Car)
    q = L2.band_solve(Mg, Cmd)
    cross = float(Car @ q)
    q2 = float(Cmd @ q)
    con2 = float(Car @ x) - cross * cross / q2 if q2 > 1e-30 else 0.0
    F = FixedF(N)
    vf2 = RF.norm_formula(F, N, al, be)
    S = L2.S_sing(N)
    return {
        "N": N,
        "B": B,
        "Kmax": Kmax,
        "ng": len(un) - 2,
        "free": math.sqrt(max(free2, 0.0) / vf2) / S,
        "Kelim": math.sqrt(max(con2, 0.0) / vf2) / S,
        "free_sq": free2,
        "Kelim_sq": con2,
        "vf2": vf2,
        "S": S,
    }


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    rows = []
    for N in MODULI:
        for B in BS:
            r = run_case(N, B)
            rows.append(r)
            print("N=%d B=%.2f Kmax=%d ng=%d free=%.8e Kelim=%.8e ratio=%.3f" % (
                N, B, r["Kmax"], r["ng"], r["free"], r["Kelim"],
                (r["Kelim"] / r["free"] if r["free"] else 0.0)), flush=True)
    with (data / "fixed_window_scan.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    with (data / "fixed_window_scan.json").open("w", encoding="utf-8") as f:
        json.dump({"baseline": "0491291", "MODULI": MODULI, "BS": BS,
                   "note": "fixed fitted f; free and one-constraint K-eliminated Green optimum"}, f, indent=2)
    print("wrote fixed_window_scan.csv")


if __name__ == "__main__":
    main()
