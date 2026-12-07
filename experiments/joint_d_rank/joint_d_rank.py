#!/usr/bin/env python3
"""Joint frequency-band + u-perpendicular experiment for the Li--Liu residual operator.

Baseline commit: bdec80a.

The script rebuilds the same discrete Hardy model as h10/core.py:
    s = [alpha + i t, beta + i t],  t in [-T,T] step dt,
    alpha = 1/log(N), beta = 1/8,
    M = M_P + M_D + M_K,  M = dt * (P - D - K) / ((1+s)(1+conj s)).

It uses the isometric admissible basis B_k of h10/core.adm_basis:
    b_k = (e^{alpha xi} e^{i xi t}, e^{beta xi} e^{i xi t}) / ||.|| .
In that basis Euclidean coefficient norm equals the Hardy norm.

Run from the repository root:
    .venv/bin/python experiments/joint_d_rank/joint_d_rank.py

The six matrices are read from h10/data when present, otherwise from the local
cache directory, otherwise rebuilt with h10.core.build.  Matrices are not
committed because one T=20 matrix is about 38 MB compressed.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import pathlib
import shutil
import sys
from typing import Any

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "h10"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import core  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
CACHE = HERE / "cache"
DATA = HERE / "data"
MODULI = (2986, 14002, 30030, 40022, 90014, 90026)
T = 20.0
DT = 0.1
BASE_COMMIT = "bdec80a"

# SHA256 over the critical arrays, independent of the .npz zip timestamps.
# These are the values published in data/summary.json for the committed
# baseline; a cache file with a known name but wrong contents is rejected.
EXPECTED_CONTENT_SHA256 = {
    2986: "9c6efd9db0b319f95e122811a763cc05237350e1296793e7953bad3db2c7525d",
    14002: "42ed0af86cbe5994e0f7eff44812a596ecc0ebacd01e057d220dc7e75c6e6745",
    30030: "6ca7beb83398e1b09f93eac04a16a2bbeac40366e29e2dff03c8e9175a8e3a9b",
    40022: "6ea65211cabc26a0114feac02a9ca13bc369fdf5836a585348feedc641cb3d67",
    90014: "c948a6acbef7199af89d9581b47d5a5c79c4e2291293c73270f22a9909448afc",
    90026: "12fc1e9cdcbf061fc86d4b28cbbffb98a309320f224272c58a89cc45a23b0e41",
}
CONTENT_KEYS = ("M", "MP", "MD", "MK", "ts", "alpha", "beta", "nt", "SN")


def sha256(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def content_sha256(rec: dict[str, np.ndarray]) -> str:
    h = hashlib.sha256()
    for key in CONTENT_KEYS:
        a = np.asarray(rec[key])
        h.update(key.encode())
        h.update(str(a.dtype).encode())
        h.update(str(a.shape).encode())
        h.update(np.ascontiguousarray(a).tobytes())
    return h.hexdigest()


def validate_matrix(N: int, rec: dict[str, np.ndarray], path: pathlib.Path) -> str:
    if int(rec["N"]) != N:
        raise RuntimeError(f"{path}: cached N={rec['N']} but expected {N}")
    if float(rec["T"]) != T or float(rec["dt"]) != DT:
        raise RuntimeError(f"{path}: cached T={rec['T']}, dt={rec['dt']} but expected T={T}, dt={DT}")
    digest = content_sha256(rec)
    expected = EXPECTED_CONTENT_SHA256[N]
    if digest != expected:
        raise RuntimeError(
            f"{path}: content SHA256 {digest} does not match published {expected}; "
            "delete the cache and rerun rather than trusting a same-named file"
        )
    return digest


def matrix_candidates(N: int) -> list[pathlib.Path]:
    name = f"op_N{N}_T{T:g}_dt{DT:g}.npz"
    return [
        CACHE / name,
        ROOT / "h10" / "data" / name,
        pathlib.Path("/tmp") / name,
        # Older ad-hoc cache used by the first run of this experiment.
        pathlib.Path("/tmp") / f"op_N{N}_T{T:g}.npz",
    ]


def load_or_build(N: int) -> tuple[dict[str, np.ndarray], str, pathlib.Path, str, str]:
    for path in matrix_candidates(N):
        if path.exists():
            d = np.load(path)
            rec = {k: d[k] for k in d.files}
            rec["N"] = int(rec["N"])
            rec["nt"] = int(rec["nt"])
            for key in ("M", "MP", "MD", "MK"):
                if key not in rec:
                    raise RuntimeError(f"{path} lacks {key}; delete it and rerun to rebuild")
            content = validate_matrix(N, rec, path)
            source = "local-cache (h10/data)" if path.parent == ROOT / "h10" / "data" else "local-cache (experiments)"
            return rec, source, path, sha256(path), content
    CACHE.mkdir(parents=True, exist_ok=True)
    print(f"[build] N={N} T={T:g} dt={DT:g}", flush=True)
    rec = core.build(N, T=T, dt=DT, verbose=True)
    path = CACHE / f"op_N{N}_T{T:g}_dt{DT:g}.npz"
    keep = {k: v for k, v in rec.items() if isinstance(v, (np.ndarray, float, int))}
    np.savez_compressed(path, **keep)
    content = validate_matrix(N, rec, path)
    return rec, "rebuilt", path, sha256(path), content


def joint_block(rec: dict[str, Any], A: float) -> dict[str, Any]:
    N = int(rec["N"])
    M = rec["M"]
    MP, MD, MK = rec["MP"], rec["MD"], rec["MK"]
    ts = rec["ts"]
    alpha = float(rec["alpha"])
    beta = float(rec["beta"])
    SN = float(rec["SN"])
    nt = int(rec["nt"])

    B, xi = core.adm_basis(alpha, beta, ts, DT)
    X0 = math.log(N / 2.0)
    tail = xi <= -X0
    above = ~tail
    Bt, Ba = B[:, tail], B[:, above]
    xt = xi[tail]

    # Hardy-normalised direction u_0 = e^tau on the tail.  adm_basis absorbs
    # sqrt(e^{2 alpha tau}+e^{2 beta tau}) into the coefficient vector.
    W = np.exp(2.0 * alpha * xt) + np.exp(2.0 * beta * xt)
    u = np.exp(xt) * np.sqrt(W)
    u = u / np.linalg.norm(u)

    E = np.diag(((xt >= -A * math.log(N)) & (xt <= -X0)).astype(float))
    if not np.any(np.diag(E)):
        raise RuntimeError("empty frequency band; increase A or T")
    ua = E @ u
    F = E - np.outer(ua, ua.conj()) / float(np.vdot(ua, ua).real)

    Bfull = (Ba.conj().T @ M @ Bt @ F) / SN
    Bj = {name: (Ba.conj().T @ X @ Bt @ F) / SN for name, X in (("P", MP), ("D", MD), ("K", MK))}

    U, sv, Vh = np.linalg.svd(Bfull, full_matrices=False)
    sA = float(sv[0])
    x = U[:, 0]
    y = Vh[0].conj()

    # Original joint singular vector pair.
    c_y = {name: float(np.real(np.vdot(x, Bj[name] @ y))) for name in ("P", "D", "K")}

    # Exact K elimination at fixed x: solve <x, B_K v> = 0.
    BK = Bj["K"]
    k = BK.conj().T @ x
    nk = float(np.linalg.norm(k))
    yk = abs(np.vdot(y, k))
    if nk < 1e-14:
        retention = 1.0
        v = y
    else:
        ratio = yk / nk
        retention = math.sqrt(max(0.0, 1.0 - ratio**2))
        alphaK = np.vdot(k, y) / (nk * nk)
        v = y - alphaK * k
        v = v / np.linalg.norm(v)

    c_Kelim = {name: float(np.real(np.vdot(x, Bj[name] @ v))) for name in ("P", "D", "K")}
    sum_Kelim = float(sum(c_Kelim.values()))

    # Reference norms on the same tail/above split.
    Bt_above = (Ba.conj().T @ M @ Bt) / SN
    s_full = float(np.linalg.norm(Bt_above, 2))
    Qu = np.eye(len(u)) - np.outer(u, u.conj())
    s_remove = float(np.linalg.norm(Bt_above @ Qu, 2))

    return {
        "N": N,
        "A": A,
        "tail_modes": int(tail.sum()),
        "band_modes": int(np.diag(E).sum()),
        "s_full_cross": s_full,
        "s_remove_u": s_remove,
        "s_A": sA,
        "retention_vs_remove_u": sA / s_remove,
        "retention_vs_full_cross": sA / s_full,
        "sv2_A": float(sv[1]),
        "k_norm": nk,
        "yk_over_k_norm": (yk / nk) if nk > 1e-14 else 0.0,
        "retention_exact_K": retention,
        "cD_y": c_y["D"],
        "cP_y": c_y["P"],
        "cK_y": c_y["K"],
        "cD_Kelim": c_Kelim["D"],
        "cP_Kelim": c_Kelim["P"],
        "cK_Kelim": c_Kelim["K"],
        "sum_c_Kelim": sum_Kelim,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-csv", default=str(DATA / "joint_d_rank.csv"))
    ap.add_argument("--out-json", default=str(DATA / "summary.json"))
    args = ap.parse_args()

    DATA.mkdir(parents=True, exist_ok=True)
    rows: list[dict[str, Any]] = []
    manifest: list[dict[str, Any]] = []
    for N in MODULI:
        rec, source, path, file_digest, content_digest = load_or_build(N)
        try:
            display_path = str(path.relative_to(ROOT))
        except ValueError:
            display_path = str(path)
        manifest.append({
            "N": N,
            "path": display_path,
            "source": source,
            "file_sha256": file_digest,
            "content_sha256": content_digest,
        })
        for A in (1.5, 2.0):
            row = joint_block(rec, A)
            row["matrix_source"] = source
            row["matrix_sha256"] = content_digest
            rows.append(row)
            print(
                "N=%d A=%.1f s_A=%.5f retention_K=%.6f cD=%.2e cP=%.5f cK=%.2e"
                % (N, A, row["s_A"], row["retention_exact_K"], row["cD_Kelim"], row["cP_Kelim"], row["cK_Kelim"]),
                flush=True,
            )

    fields = list(rows[0].keys())
    with open(args.out_csv, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)

    summary = {
        "baseline_commit": BASE_COMMIT,
        "model": {
            "T": T,
            "dt": DT,
            "alpha": "1/log(N)",
            "beta": 1 / 8,
            "basis": "h10/core.adm_basis; Euclidean coefficient norm = Hardy norm",
            "bands": "E_A = projection to [-A log N, -log(N/2)]",
            "projection": "F_A = E_A - (E_A u)(E_A u)^*/||E_A u||^2, u = e^tau tail direction",
            "K_elimination": "v = normalize(y - <k,y>/||k||^2 k), k = B_K^* x",
        },
        "matrices": manifest,
        "csv": str(args.out_csv),
    }
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"wrote {args.out_csv} and {args.out_json}")


if __name__ == "__main__":
    main()
