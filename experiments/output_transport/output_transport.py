#!/usr/bin/env python3
"""Cross-transport of optimal output directions between N=90014 and N=90026.

Baseline: commit cfb862c.

Use the A=2, u-perp joint cross-block G M F_A.  For each modulus take the top
left singular vector x_N.  Transport a source x_s to a target modulus in the
common physical coordinate u = e^{-tau}/N:

    tau_target = tau_source + log(N_source/N_target),

so the transported profile is p_t(tau) = p_s(tau - log(N_s/N_t)) with
p = c / sqrt(e^{2 alpha tau}+e^{2 beta tau}) in the admissible basis.

Then fix the target output x_t, re-optimize the input in ran F_A with the
target's own zero-K constraint, and report the normalized value.  Diagonal
entries are each modulus's own x_N.

This is a numerical experiment, not a Lean proof.
"""
from __future__ import annotations

import csv
import importlib.util
import json
import math
import pathlib
import sys

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h10", ROOT / "experiments" / "joint_d_rank"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import core  # noqa: E402
import joint_d_rank as JD  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "data"
TARGETS = (90014, 90026)
A = 2.0


def setup(N: int) -> dict:
    rec, source, path, file_digest, content_digest = JD.load_or_build(N)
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
        "sv": sv,
    }


def transport_column(
    x: np.ndarray,
    src: dict,
    tgt: dict,
    pad_zero_endpoints: bool = False,
    return_metrics: bool = False,
):
    """Map an output vector in common u = e^{-tau}/N coordinates."""
    xi = src["xi"]
    a = xi[src["above"]]
    b = xi[tgt["above"]]
    Ws = np.exp(2.0 * src["alpha"] * a) + np.exp(2.0 * src["beta"] * a)
    ps = x / np.sqrt(Ws)
    delta = math.log(src["N"] / tgt["N"])
    os_ = np.argsort(a)
    ot = np.argsort(b)
    aa = a[os_]
    pp = ps[os_]
    if pad_zero_endpoints:
        da = float(np.median(np.diff(aa)))
        aa = np.concatenate(([aa[0] - da], aa, [aa[-1] + da]))
        pp = np.concatenate(([0.0], pp, [0.0]))
    arg = b[ot] - delta
    outside = (arg < aa[0]) | (arg > aa[-1])
    pt_sorted = np.interp(arg, aa, pp, left=0.0, right=0.0)
    pt = np.empty_like(pt_sorted)
    pt[ot] = pt_sorted
    Wt = np.exp(2.0 * tgt["alpha"] * b) + np.exp(2.0 * tgt["beta"] * b)
    c = pt * np.sqrt(Wt)
    n = np.linalg.norm(c)
    if n == 0:
        raise RuntimeError("transported vector has zero norm")
    c = c / n
    if not return_metrics:
        return c
    padded = transport_column(x, src, tgt, pad_zero_endpoints=True)
    dropped = 0.0 if not np.any(outside) else float(
        np.linalg.norm(padded - c) / max(np.linalg.norm(padded), 1e-30)
    )
    return c, {
        "dropped_endpoint_modes": int(np.count_nonzero(outside)),
        "endpoint_profile_difference": dropped,
    }


def k_eliminated_value(d: dict, x: np.ndarray) -> tuple[float, float, float]:
    Arow = x.conj() @ d["Bfull"]
    s0 = float(np.linalg.norm(Arow))
    Krow = x.conj() @ d["BK"]
    k = Krow.conj()
    nk = float(np.linalg.norm(k))
    y = Arow.conj() / s0
    ratio = (abs(np.vdot(y, k)) ** 2 / nk**2) if nk > 1e-14 else 0.0
    value = s0 * math.sqrt(max(0.0, 1.0 - ratio))
    return s0, value, math.sqrt(max(0.0, 1.0 - ratio))


def subspace_cosines(src: dict, tgt: dict, k: int) -> list[float]:
    Z = np.column_stack([transport_column(src["U"][:, j], src, tgt) for j in range(k)])
    Z, _ = np.linalg.qr(Z)
    Xt = tgt["U"][:, :k]
    return [float(c) for c in np.linalg.svd(Xt.conj().T @ Z, compute_uv=False)]


def main() -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    data = {N: setup(N) for N in TARGETS}
    rows = []
    for tgt_N in TARGETS:
        tgt = data[tgt_N]
        _, own_val, own_ret = k_eliminated_value(tgt, tgt["U"][:, 0])
        for src_N in TARGETS:
            src = data[src_N]
            if src_N == tgt_N:
                x = tgt["U"][:, 0]
                xp = x
                metrics = {"dropped_endpoint_modes": 0, "endpoint_profile_difference": 0.0}
            else:
                x, metrics = transport_column(src["U"][:, 0], src, tgt, return_metrics=True)
                xp = transport_column(src["U"][:, 0], src, tgt, pad_zero_endpoints=True)
            overlap = float(abs(np.vdot(tgt["U"][:, 0], x)))
            s0, value, ret = k_eliminated_value(tgt, x)
            s0p, valuep, retp = k_eliminated_value(tgt, xp)
            overlapp = float(abs(np.vdot(tgt["U"][:, 0], xp)))
            cos = {f"k{k}": subspace_cosines(src, tgt, k) for k in (1, 2, 3, 5)}
            rows.append({
                "target_N": tgt_N,
                "source_N": src_N,
                "overlap_x": overlap,
                "s_noK": s0,
                "value_K": value,
                "own_value": own_val,
                "ratio_to_own": value / own_val,
                "retention_K": ret,
                "dropped_endpoint_modes": metrics["dropped_endpoint_modes"],
                "endpoint_profile_difference": metrics["endpoint_profile_difference"],
                "overlap_padded": overlapp,
                "value_K_padded": valuep,
                "ratio_to_own_padded": valuep / own_val,
                "subspace_k1": cos["k1"][0],
                "subspace_k2_min": min(cos["k2"]),
                "subspace_k2_mean": sum(cos["k2"]) / len(cos["k2"]),
                "subspace_k3_min": min(cos["k3"]),
                "subspace_k3_mean": sum(cos["k3"]) / len(cos["k3"]),
                "subspace_k5_min": min(cos["k5"]),
                "subspace_k5_mean": sum(cos["k5"]) / len(cos["k5"]),
            })
            print(
                "target=%d source=%d overlap=%.6f value=%.6f ratio=%.6f"
                % (tgt_N, src_N, overlap, value, value / own_val),
                flush=True,
            )

    csv_path = DATA / "output_transport.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    summary = {
        "baseline": "cfb862c",
        "model": "A=2, u-perp joint cross-block G M F_A; T=20, dt=0.1",
        "transport": "u=e^{-tau}/N; tau_target=tau_source+log(N_source/N_target); normalized in target Hardy norm",
        "k_constraint": "re-optimize input with the target's own <x,B_K v>=0 constraint",
        "rows": rows,
    }
    with (DATA / "summary.json").open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"wrote {csv_path} and {DATA / 'summary.json'}")


if __name__ == "__main__":
    main()
