#!/usr/bin/env python3
"""Old bump vs a fitted smooth output window, and a Green comparison.

Baseline: commit f856022 / cfb862c.

Steps:
 1. Build the old fixed bump as a physical Riesz window and measure its
    projection on the leading 3 output singular space and its discrete
    zero-K score.
 2. Fit a real smooth compactly supported f on (0,1/2) from a small bump
    basis using N=90014 and N=90026 only; freeze the coefficients and test
    N=40022.
 3. Compare the same fitted f with the Green optimum in the current
    single-shift formula (f support inside (0, N/10), g in [1/2,1]).
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys

import numpy as np
from scipy.optimize import minimize

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h10", ROOT / "experiments" / "joint_d_rank", ROOT / "certify", ROOT / "h2" / "d"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import core  # noqa: E402
import joint_d_rank as JD  # noqa: E402
import opt_g as OG  # noqa: E402
from riesz_f import bump_b, bump_bd, norm_formula  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "data"
TRAIN = (90014, 90026)
TEST = 40022
A = 2.0

# Basis supports in the physical u variable.  They lie inside (0,1/2); the
# largest endpoint is 0.1 so the single-shift Green formula applies.
FIT_SUPPORTS = (
    (1e-4, 1e-3),
    (1e-3, 0.01),
    (0.01, 0.03),
    (0.03, 0.06),
    (0.06, 0.1),
)
# Selected on N=90014/90026 by a deterministic random search followed by a
# local simplex refinement; coefficients are frozen before N=40022 is used.
FIT_COEFFS = np.array([0.98784, 0.15437692, -0.01777036, -0.00404215, -0.00279045])


def setup(N: int) -> dict:
    rec, source, path, fd, cd = JD.load_or_build(N)
    M, MK = rec["M"], rec["MK"]
    ts = rec["ts"]
    alpha = float(rec["alpha"])
    beta = float(rec["beta"])
    SN = float(rec["SN"])
    B, xi = core.adm_basis(alpha, beta, ts, 0.1)
    X0 = math.log(N / 2.0)
    tail = xi <= -X0
    above = ~tail
    Bt, Ba = B[:, tail], B[:, above]
    xt = xi[tail]
    Wt = np.exp(2.0 * alpha * xt) + np.exp(2.0 * beta * xt)
    u = np.exp(xt) * np.sqrt(Wt)
    u = u / np.linalg.norm(u)
    E = np.diag(((xt >= -A * math.log(N)) & (xt <= -X0)).astype(float))
    ua = E @ u
    F = E - np.outer(ua, ua.conj()) / float(np.vdot(ua, ua).real)
    Bfull = (Ba.conj().T @ M @ Bt @ F) / SN
    BK = (Ba.conj().T @ MK @ Bt @ F) / SN
    U, sv, Vh = np.linalg.svd(Bfull, full_matrices=False)
    return {
        "N": N,
        "SN": SN,
        "xi": xi,
        "alpha": alpha,
        "beta": beta,
        "above": above,
        "Bfull": Bfull,
        "BK": BK,
        "U": U,
    }


def k_value(d: dict, x: np.ndarray) -> tuple[float, float]:
    Arow = x.conj() @ d["Bfull"]
    s0 = float(np.linalg.norm(Arow))
    Krow = x.conj() @ d["BK"]
    k = Krow.conj()
    nk = float(np.linalg.norm(k))
    y = Arow.conj() / s0
    ratio = (abs(np.vdot(y, k)) ** 2 / nk**2) if nk > 1e-14 else 0.0
    return s0, s0 * math.sqrt(max(0.0, 1.0 - ratio))


def x_from_V(d: dict, Vfun) -> np.ndarray:
    tau = d["xi"][d["above"]]
    u = np.exp(-tau) / d["N"]
    W = np.exp(2.0 * d["alpha"] * tau) + np.exp(2.0 * d["beta"] * tau)
    c = Vfun(u) / np.sqrt(W)
    return c / np.linalg.norm(c)


def old_bump_window(N: int):
    M = N / 20.0

    def f(u):
        return bump_b(N * np.asarray(u, dtype=float), M, 2 * M)

    def fd(u):
        return N * bump_bd(N * np.asarray(u, dtype=float), M, 2 * M)

    return f, fd


def fitted_window():
    def f(u):
        u = np.asarray(u, dtype=float)
        out = np.zeros_like(u)
        for c, (a, b) in zip(FIT_COEFFS, FIT_SUPPORTS):
            out = out + c * bump_b(u, a, b)
        return out

    def fd(u):
        u = np.asarray(u, dtype=float)
        out = np.zeros_like(u)
        for c, (a, b) in zip(FIT_COEFFS, FIT_SUPPORTS):
            out = out + c * bump_bd(u, a, b)
        return out

    return f, fd


def V_of(f, fd):
    return lambda u: np.sqrt(u) * (f(u) / 2.0 - u * fd(u))


class CustomF:
    def __init__(self, f, fd, a0, a1, N):
        self._f, self._fd, self.a0, self.a1, self.N = f, fd, a0, a1, N

    def f(self, u):
        return self._f(u)

    def fd(self, u):
        return self._fd(u)

    def supp_u(self):
        return self.a0, self.a1

    def supp_tau(self, N=None):
        N = self.N if N is None else N
        return -math.log(N * self.a1), -math.log(N * self.a0)

    def V(self, u):
        u = np.asarray(u, dtype=float)
        return np.sqrt(u) * (self._f(u) / 2.0 - u * self._fd(u))


def q_opt_custom_f(N: int, f, fd, fa: float, fb: float, g_lo: float, g_hi: float, Lam, ngrid=300001, ngl=600):
    """Single-shift Green optimum for an arbitrary f inside (0,N/10)."""
    blo, bhi = fa * N, fb * N
    m_lo, m_hi = int(math.ceil(blo)), int(math.floor(bhi))
    ms = np.arange(m_lo, m_hi + 1)
    bs = f(ms / N)
    keep = (np.gcd(ms, N) == 1) & (bs != 0.0)
    ms, bs = ms[keep], bs[keep]
    P = np.concatenate([1.0 + ms / N, 1.0 - ms / N])
    C = np.concatenate([Lam[ms] * bs * Lam[N + ms] / N, -Lam[ms] * bs * Lam[N - ms] / N])
    nz = C != 0.0
    P, C = P[nz], C[nz]

    xg, wq = np.polynomial.legendre.leggauss(ngl)
    wg = (0.5 * (bhi - blo) * xg + 0.5 * (bhi + blo))
    wt = 0.5 * (bhi - blo) * wq
    bw = f(wg / N)
    Qp = np.concatenate([1.0 + wg / N, 1.0 - wg / N])
    Cq = np.concatenate([bw * wt / N, -bw * wt / N])
    nz = Cq != 0.0
    Qp, Cq = Qp[nz], Cq[nz]

    G = OG.Green1D(N, 1.0 / math.log(N), 0.125, g_lo, g_hi, ngrid=ngrid)
    aa = C * np.sqrt(P)
    bb = Cq * np.sqrt(Qp)
    v = float(aa @ G.K(P, P) @ aa)
    cross = float(aa @ G.K(P, Qp) @ bb)
    jj = float(bb @ G.K(Qp, Qp) @ bb)
    val = v - cross**2 / jj
    F = CustomF(f, fd, fa, fb, N)
    nf2 = norm_formula(F, N, 1.0 / math.log(N), 0.125)
    Q = math.sqrt(2.0 * math.pi * val) / math.sqrt(nf2)
    return {"Q": Q, "val": val, "nf": math.sqrt(nf2), "natoms": int(len(P) // 2)}


def main() -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    data = {N: setup(N) for N in (*TRAIN, TEST)}
    own = {N: k_value(data[N], data[N]["U"][:, 0])[1] for N in data}
    rows = []

    for label, f, fd, fa, fb in [
        ("old_bump", *old_bump_window(TRAIN[0]), 0.05, 0.1),
        ("fitted", *fitted_window(), FIT_SUPPORTS[0][0], FIT_SUPPORTS[-1][1]),
    ]:
        for N, d in data.items():
            x = x_from_V(d, V_of(f, fd))
            overlap = float(np.linalg.norm(d["U"][:, :3].conj().T @ x))
            s0, value = k_value(d, x)
            rows.append({
                "window": label,
                "N": N,
                "u_support": "[%g,%g]" % (fa, fb),
                "U3_overlap": overlap,
                "s_noK": s0,
                "value_K": value,
                "own_value": own[N],
                "ratio_to_own": value / own[N],
            })
            print("%s N=%d U3=%.6f value=%.6f ratio=%.6f" % (label, N, overlap, value, value / own[N]), flush=True)

    # Green comparison for the fitted f on the two training moduli.
    f, fd = fitted_window()
    green_rows = []
    for N in TRAIN:
        Lam, _ = OG.sieve_Lambda(int(1.2 * N) + 10)
        g = q_opt_custom_f(N, f, fd, FIT_SUPPORTS[0][0], FIT_SUPPORTS[-1][1], 0.5, 1.0, Lam)
        green_rows.append({
            "N": N,
            "Q_green": g["Q"],
            "Q_green_over_S": g["Q"] / OG.S_sing(N),
            "discrete_value": next(r["value_K"] for r in rows if r["window"] == "fitted" and r["N"] == N),
            "discrete_over_S": next(r["value_K"] for r in rows if r["window"] == "fitted" and r["N"] == N),
            "green_over_discrete": (g["Q"] / OG.S_sing(N)) / next(r["value_K"] for r in rows if r["window"] == "fitted" and r["N"] == N),
            "natoms": g["natoms"],
        })
        print("Green N=%d Q=%.6g Q/S=%.6g" % (N, g["Q"], g["Q"] / OG.S_sing(N)), flush=True)

    csv_path = DATA / "smooth_window.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    green_path = DATA / "green_compare.csv"
    with green_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(green_rows[0].keys()))
        w.writeheader()
        w.writerows(green_rows)

    summary = {
        "baseline": "f856022",
        "fit_supports": FIT_SUPPORTS,
        "fit_coefficients": FIT_COEFFS.tolist(),
        "fit_train": [90014, 90026],
        "test": TEST,
        "note": "fitted coefficients are frozen before evaluating N=40022",
    }
    with (DATA / "summary.json").open("w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    print(f"wrote {csv_path} and {green_path}")


if __name__ == "__main__":
    main()
