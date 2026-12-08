#!/usr/bin/env python3
"""Recontract the certified shift increments on fixed normalized lag bands."""
from __future__ import annotations

import argparse
import csv
from pathlib import Path

from flint import arb, ctx

import certify_bump2_reverse_triangle as cert
from certify_bump2_joined_branches import emit_bounds, stored_interval

LAG_EDGES = (0, 1, 2, 4, 8, 12, 16)  # In eighths of K.
CHANNELS = ("arithmetic", "residual")
EXPONENTS = (12, 13, 15, 16, 17, 18, 19)
SCOPES = ("both_large", "touches_smaller", "all")


def read_rows(path):
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def certify(summary, increments):
    j, K = int(summary["j"]), int(summary["K"])
    large_start = max(9, (K+1)//2)
    shifts = range(9, 2*K)
    if [int(row["k"]) for row in increments] != list(shifts):
        raise ValueError(f"Missing, duplicated, or reordered increments at j={j}")
    values = {name: {k: stored_interval(row, f"{name}_increment")
                     for k, row in zip(shifts, increments, strict=True)} for name in CHANNELS}
    w = {}
    suffix = arb(0)
    for k in reversed(shifts):
        if k >= K:
            suffix += 1/arb(K*k*k)
        w[k] = suffix

    bands = tuple(zip(LAG_EDGES[:-1], LAG_EDGES[1:], strict=True))
    partial = {(scope, band): [0, arb(0), arb(0)] for scope in SCOPES[:2] for band in bands}
    for h in shifts:
        scope = "both_large" if h >= large_start else "touches_smaller"
        for l in range(h+1, 2*K):
            band = next(b for b in bands if 8*(l-h) < K*b[1])
            row = partial[scope, band]
            row[0] += 1
            for i, name in enumerate(CHANNELS, start=1):
                row[i] += 2*w[l]*values[name][h]*values[name][l]

    def combine(*parts):
        return [sum(v) for v in zip(*parts, strict=True)]

    for band in bands:
        partial["all", band] = combine(*(partial[s, band] for s in SCOPES[:2]))

    rows = []
    for scope in SCOPES:
        total = combine(*(partial[scope, band] for band in bands))
        diagonal = [sum((w[k]*values[name][k]**2 for k in shifts
                         if scope == "all" or (k >= large_start) == (scope == "both_large")),
                        arb(0)) for name in CHANNELS]
        for i, name in enumerate(CHANNELS):
            if scope == "all":
                total[i+1] = total[i+1].intersection(stored_interval(summary, f"{name}_cross"))
                diagonal[i] = diagonal[i].intersection(stored_interval(summary, f"{name}_diagonal"))
        for band, data in [(b, partial[scope, b]) for b in bands] + [(None, total)]:
            lower, upper = band if band else ("", "")
            row = dict(j=j, K=K, large_start=large_start, scope=scope,
                       lag_lo_eighths=lower, lag_hi_eighths=upper, pairs=data[0])
            for i, name in enumerate(CHANNELS):
                emit_bounds(row, f"{name}_cross", data[i+1])
                if band is None:
                    emit_bounds(row, f"{name}_diagonal", diagonal[i])
            rows.append(row)
    pair_count = sum(partial["all", band][0] for band in bands)
    if pair_count != len(shifts)*(len(shifts)-1)//2:
        raise ArithmeticError(f"Lag partition does not cover all distinct shifts at j={j}")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=cert.DATA)
    parser.add_argument("--output", type=Path, default=cert.DATA/"bump2_lag_bands.csv")
    args = parser.parse_args()
    ctx.prec = 128
    cert.DIGITS = 21
    summary = {int(r["j"]): r for r in read_rows(args.data_dir/"bump2_shift_cross.csv")}
    increments = read_rows(args.data_dir/"bump2_shift_cross_increments.csv")
    rows = [r for j in EXPONENTS for r in certify(summary[j], [s for s in increments if int(s["j"]) == j])]
    fields = list(dict.fromkeys(key for row in rows for key in row))
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
