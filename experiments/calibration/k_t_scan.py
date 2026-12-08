#!/usr/bin/env python3
"""Signed K-block scan with the (2.12) factor formula.

K_N(s,zbar) = S(N)(pi/N)^w P_N(w) zeta(1-w) X1(s)X1(zbar), w=s+zbar,
with X1 computed from a loggamma difference and P_N from the exp1 tail model.

The Toeplitz product is FFT-based at large T; the direct h6 _toeplitz_quad is
used for the T=40 regression.
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys

import numpy as np
from scipy.signal import fftconvolve
from scipy.special import loggamma

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h6", ROOT / "routeb", ROOT / "certify", ROOT / "experiments" / "smooth_window", ROOT / "experiments" / "calibration"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import lib as H6  # noqa: E402
import ll_core as LC  # noqa: E402
import num_core as NC  # noqa: E402
import windows as W  # noqa: E402

N = 194
ALPHA = 0.06
BETA = 0.125
DT = 0.0125
TS = (40.0, 320.0, 480.0, 640.0)
X_DEFAULT = 3.0e5
X_SMALL = 3.0e4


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


def X1(u):
    u = np.asarray(u, dtype=np.complex128)
    return np.exp(loggamma(0.75 - u / 2.0) - loggamma(0.75 + u / 2.0))


def toeplitz_direct(x, y, h):
    M = len(x)
    out = 0.0 + 0.0j
    ar = np.arange(M)
    for k0 in range(0, M, 256):
        ks = np.arange(k0, min(k0 + 256, M))
        T = h[ks[:, None] - ar[None, :] + (M - 1)]
        out += np.dot(x[ks], T @ y)
    return complex(out)


def toeplitz_fft(x, y, h):
    # h is indexed by lags -(M-1)..M-1.  A full linear convolution places the
    # k-th diagonal at index M-1+k; slicing once counts every diagonal once.
    M = len(x)
    conv = fftconvolve(h, y)
    return complex(np.dot(x, conv[M - 1:2 * M - 1]))


def pn_batch(w, X):
    primes = LC.primes_upto(int(X)).astype(float)
    primes = primes[primes > 2]
    lpr = np.log(primes)
    return np.exp(NC.logPN_batch(w, N, X=X, primes=primes, LPR=lpr))


def k_value(vf, vg, T, dt, X, fft=True, s_grid=None):
    s, ts, M = H6.make_grid(ALPHA, BETA, T, dt)
    if s_grid is not None:
        s = s_grid
    d = 1.0 / (1.0 + s)
    lags = np.arange(-(M - 1), M)
    rhos = {(0, 0): 2 * ALPHA, (0, 1): ALPHA + BETA, (1, 0): ALPHA + BETA, (1, 1): 2 * BETA}
    SN = LC.S_ser(N)
    Kq = 0.0 + 0.0j
    for (a, b), rho in rhos.items():
        w = rho + 1j * lags * dt
        PN = pn_batch(w, X)
        z = NC.zeta_derivs(1.0 - w)[0]
        h = SN * np.exp(w * math.log(math.pi / N)) * PN * z
        sa = s[a * M:(a + 1) * M]
        sb = s[b * M:(b + 1) * M]
        x = np.conj(vf[a]) * d[a * M:(a + 1) * M] * X1(sa)
        y = np.conj(d[b * M:(b + 1) * M]) * vg[b] * X1(np.conj(sb))
        Kq += (toeplitz_fft if fft else toeplitz_direct)(x, y, h)
    return -(dt * dt) * Kq


def main():
    data = pathlib.Path(__file__).resolve().parent / "data"
    data.mkdir(parents=True, exist_ok=True)
    F = Prof(W.fitted_f, W.fitted_fd, W.FA, W.FB, N)
    G = Prof(W.g, W.gd, W.GA, W.GB, N)
    rows = []
    for T in TS:
        s, ts, M = H6.make_grid(ALPHA, BETA, T, DT)
        vf = H6.riesz_vec(F, N, ALPHA, BETA, ts, npanel=1600)
        vg = H6.riesz_vec(G, N, ALPHA, BETA, ts, npanel=1600)
        # Validate FFT against direct at the small grid.
        Xscan = X_DEFAULT if T <= 40.0 else X_SMALL
        K = k_value(vf, vg, T, DT, Xscan, fft=(T > 40.0), s_grid=s)
        Kdirect = None
        Kfft = None
        if T <= 40.0:
            Kdirect = k_value(vf, vg, T, DT, X_DEFAULT, fft=False, s_grid=s)
            Kfft = k_value(vf, vg, T, DT, X_DEFAULT, fft=True, s_grid=s)
            diff = abs(Kfft - Kdirect)
            assert diff < 1e-12, "FFT/direct Toeplitz mismatch at T=40: %g" % diff
            print("T=%g FFT-vs-direct complex difference %.3e" % (T, diff), flush=True)
        rows.append({
            "N": N,
            "T": T,
            "dt": DT,
            "X": Xscan,
            "K": K.real,
            "K_imag": K.imag,
            "K_direct": "" if Kdirect is None else Kdirect.real,
            "fft_minus_direct": "" if Kdirect is None else (Kfft - Kdirect).real,
        })
        print("T=%g X=%g K=%.12e direct=%s" % (
            T, Xscan, K.real, "" if Kdirect is None else "%.12e" % Kdirect.real), flush=True)

    # One X variation at T=320 to test the prime-tail model.
    T = 320.0
    s, ts, M = H6.make_grid(ALPHA, BETA, T, DT)
    vf = H6.riesz_vec(F, N, ALPHA, BETA, ts, npanel=1600)
    vg = H6.riesz_vec(G, N, ALPHA, BETA, ts, npanel=1600)
    for X in (1.0e4, X_SMALL):
        K = k_value(vf, vg, T, DT, X, fft=True, s_grid=s)
        rows.append({
            "N": N,
            "T": T,
            "dt": DT,
            "X": X,
            "K": K.real,
            "K_imag": K.imag,
            "K_direct": "",
            "fft_minus_direct": "",
        })
        print("T=%g X=%g K=%.12e" % (T, X, K.real), flush=True)

    with (data / "k_t_scan.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    with (data / "k_t_summary.json").open("w", encoding="utf-8") as f:
        json.dump({"baseline": "6409bff", "N": N, "alpha": ALPHA, "beta": BETA,
                   "dt": DT, "TS": TS, "X_default": X_DEFAULT, "X_small": X_SMALL}, f, indent=2)
    print("wrote k_t_scan.csv")


if __name__ == "__main__":
    main()
