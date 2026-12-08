"""Precise calibration windows.

f is the frozen five-bump fitted output window from experiments/smooth_window.
g0 = bump(u; 0.9, 1.0), g1 = bump(u; 0.9, 0.95), and
g = g0 - c*g1 with c = J_f(g0)/J_f(g1), so J_f(g)=0.

V_h(u) = sqrt(u)*(h(u)/2 - u h'(u)).
"""
from __future__ import annotations

import math
import pathlib
import sys

import numpy as np
from scipy.integrate import quad

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "certify", ROOT / "experiments" / "smooth_window"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import riesz_f as RF  # noqa: E402
from smooth_window import FIT_COEFFS, FIT_SUPPORTS  # noqa: E402

FA = 1e-4
FB = 0.1
GA = 0.9
GB = 1.0
G1B = 0.95


def fitted_f(u):
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    for c, (a, b) in zip(FIT_COEFFS, FIT_SUPPORTS):
        out = out + c * RF.bump_b(u, a, b)
    return out


def fitted_fd(u):
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    for c, (a, b) in zip(FIT_COEFFS, FIT_SUPPORTS):
        out = out + c * RF.bump_bd(u, a, b)
    return out


def g0(u):
    return RF.bump_b(u, GA, GB)


def g0d(u):
    return RF.bump_bd(u, GA, GB)


def g1(u):
    return RF.bump_b(u, GA, G1B)


def g1d(u):
    return RF.bump_bd(u, GA, G1B)


def Jfun(f, g, k: float = 1.0) -> float:
    return quad(
        lambda u: float(f(np.array([u]))[0])
        * (float(g(np.array([u + k]))[0]) - float(g(np.array([k - u]))[0])),
        FA,
        FB,
        limit=300,
        epsabs=1e-14,
        epsrel=1e-13,
    )[0]


def g_coefficient() -> float:
    return Jfun(fitted_f, g0) / Jfun(fitted_f, g1)


def g(u):
    return g0(u) - g_coefficient() * g1(u)


def gd(u):
    return g0d(u) - g_coefficient() * g1d(u)


def V(h, hd):
    return lambda u: np.sqrt(np.asarray(u, dtype=float)) * (
        h(u) / 2.0 - np.asarray(u, dtype=float) * hd(u)
    )


V_f = V(fitted_f, fitted_fd)
V_g = V(g, gd)
