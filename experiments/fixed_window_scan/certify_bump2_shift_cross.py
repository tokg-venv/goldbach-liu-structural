#!/usr/bin/env python3
"""Certify the diagonal, cross terms, and whole Hardy band from integer moments."""
from __future__ import annotations

import argparse
import csv
from pathlib import Path

from flint import arb, ctx
import numpy as np

from bump2_prime_pairs import sieve
from certify_bump2_joined_branches import emit_bounds
from certify_bump2_moving_band import STRIP_CELLS, certify_band, floor_fifth_root, model_strips
import certify_bump2_outer_gaps as outer
import certify_bump2_reverse_triangle as cert


def bump_log_cells(N, count):
    """Precompute the first two derivatives of b(t) log(Nx(t))."""
    step = arb(1000)/(9*N)
    length = arb(9)/1000
    margins = []
    for i in range(count):
        t = arb(2*i + 1)/(2*count)
        x = arb(1)/1000 + length*t
        y = 1/(t*(1-t))
        dy = (2*t-1)*y**2
        ddy = 2*y**2 + 2*(2*t-1)**2*y**3
        b = cert.bump(t)
        b1, b2 = -b*dy, b*(dy**2-ddy)
        a, a1 = (N*x).log(), length/x
        m0 = ((count + 9*i)*N + 1000*count-1)//(1000*count)
        delta = step*m0 - arb(1)/9 - t
        margins.append((x, delta, b*a, b1*a+b*a1, b2*a+2*b1*a1-b*a1**2))
    return margins


def branch_weights(records, N, K, k, side, margins, need_strips):
    """Return masses divided by N, with the singular series still factored out."""
    count = len(margins)
    step, width = arb(1000)/(9*N), arb(9)/1000
    root = arb(k).sqrt()
    # Taylor remainder |g'''|/(6*(2*count)^3) for each ordinary prime pair.
    error = 100000*arb(N).log()*arb(N*(2*K+1)).log()*(k+arb(1)/100).sqrt()/(48*count**3)
    plain = arb(0)
    weighted = arb(0)
    strips = [arb(0) for _ in range(STRIP_CELLS)] if need_strips else None
    for kind, values in records:
        if kind == "M":
            cell, c, r1, r2 = values
            x, offset, a, da, dda = margins[cell]
            e1 = c*offset + step*r1
            e2 = c*offset**2 + 2*step*offset*r1 + step**2*r2
            z = k + side*x
            logz, slope = (N*z).log(), side*width/z
            v = a*logz
            v1 = da*logz + a*slope
            v2 = dda*logz + 2*da*slope - a*slope**2
            radical = z.sqrt()
            flat = root*(c*v + e1*v1 + e2*v2/2)
            actual = radical*(c*v + e1*(v1+v*slope/2) + e2*(v2+v1*slope-v*slope**2/4)/2)
            radius = c*error
            flat = (flat-radius).union(flat+radius).nonnegative_part()
            actual = (actual-radius).union(actual+radius).nonnegative_part()
        else:
            m, p, q = values
            t = arb(1000*m-N)/(9*N)
            cell = ((1000*m-N)*count)//(9*N)
            v = cert.bump(t)*cert.log_prime(p)*cert.log_prime(q)
            flat, actual = root*v, (k+side*arb(m)/N).sqrt()*v
        plain += flat
        weighted += actual
        if strips is not None:
            strips[cell*STRIP_CELLS//count] += actual
    return plain/N, weighted/N, None if strips is None else [mass/N for mass in strips]


def read_moments(path, j, N, K):
    """Read and validate every branch before evaluating the saved moment data."""
    with path.open(encoding="ascii") as stream:
        name, exponent, modulus, band, bins = stream.readline().split()
        count = int(bins)
        if (name != "bump2" or (int(exponent), int(modulus), int(band)) != (j, N, K)
                or count < STRIP_CELLS or count % STRIP_CELLS):
            raise ValueError(f"Invalid moment header in {path}")
        margins = bump_log_cells(N, count)
        line = stream.readline().split()
        for k in range(1, 2*K + 1):
            for side in (1, -1):
                if line != ["B", str(k), str(side)]:
                    raise ValueError(f"Missing or out-of-order branch {(k, side)} in {path}")
                records = []
                line = stream.readline().split()
                while line and line[0] in ("M", "P"):
                    kind = line[0]
                    values = tuple(map(int, line[1:]))
                    if ((kind == "M" and not (len(values) == 4 and 0 <= values[0] < count and values[1] > 0))
                            or (kind == "P" and len(values) != 3)):
                        raise ValueError(f"Invalid moment record in {path}")
                    records.append((kind, values))
                    line = stream.readline().split()
                yield k, side, branch_weights(records, N, K, k, side, margins, k >= K)
        if line != ["end"] or stream.read().strip():
            raise ValueError(f"Missing end marker or extra records in {path}")


def split_mean_square(K, increments, prefix):
    """Contract the diagonal and cross terms with the common suffix weight."""
    weights = {k: 1/arb(K*k*k) for k in range(K, 2*K)}
    suffix = diagonal = cross = arb(0)
    for k in range(2*K-1, 8, -1):
        suffix += weights.get(k, 0)
        diagonal += suffix*increments[k]**2
        cross += 2*suffix*increments[k]*prefix[k-1]
    total = sum(weight*prefix[k]**2 for k, weight in weights.items())
    return total.intersection(diagonal+cross), diagonal, cross.intersection(total-diagonal)


def evaluate(j, moments, series, model, strip_models):
    N = cert.BASE*2**j
    K = floor_fifth_root(N)
    bands = read_moments(moments, j, N, K)
    full, fresh, raw = [arb(0)], [arb(0)], [arb(0)]
    true_steps, raw_steps = [arb(0)], [arb(0)]
    all_arithmetic = late_arithmetic = late_plain = all_model = late_model = arb(0)
    branches = {}
    for k in range(1, 2*K + 1):
        _, _, (plain_plus, actual_plus, plus) = next(bands)
        _, _, (plain_minus, actual_minus, minus) = next(bands)
        plain = plain_plus-plain_minus
        actual = actual_plus-actual_minus
        model_k = model[k-1]
        if k >= K:
            branches[k] = ([value/series for value in plus], [value/series for value in minus])
        all_arithmetic += actual
        all_model += model_k
        full.append(all_arithmetic/series-all_model)
        if k > 8:
            late_arithmetic += actual
            late_model += model_k
            late_plain += plain
        fresh.append(late_arithmetic/series-late_model)
        raw.append(late_plain/series)
        true_steps.append(actual/series-model_k)
        raw_steps.append(plain/series)
    if next(bands, None) is not None:
        raise ValueError("Unexpected extra branch")
    cert.log_prime.cache_clear()
    row = certify_band(j, N, K, full, fresh, branches, strip_models)
    for label, steps, prefix in (("arithmetic", raw_steps, raw), ("residual", true_steps, fresh)):
        for field, value in zip(("mean_square", "diagonal", "cross"),
                                split_mean_square(K, steps, prefix), strict=True):
            emit_bounds(row, f"{label}_{field}", value)
    increments = []
    for k in range(9, 2*K):
        entry = dict(j=j, k=k)
        emit_bounds(entry, "arithmetic_increment", raw_steps[k])
        emit_bounds(entry, "residual_increment", true_steps[k])
        increments.append(entry)
    return row, increments


def write_table(path, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moments-dir", type=Path, required=True)
    parser.add_argument("--j", type=int, nargs="+", default=list(range(12, 14))+list(range(15, 20)))
    parser.add_argument("--output", type=Path, default=cert.DATA/"bump2_shift_cross.csv")
    parser.add_argument("--increments", type=Path, default=cert.DATA/"bump2_shift_cross_increments.csv")
    args = parser.parse_args()
    if min(args.j) < 0 or max(args.j) > 19:
        parser.error("integer scans are supported for 0 <= j <= 19")
    ctx.prec = 128
    cert.DIGITS = 21
    max_shift = 2*floor_fifth_root(cert.BASE*2**max(args.j))
    first_strip = floor_fifth_root(cert.BASE*2**min(args.j))
    prime, _ = sieve(cert.PRIME_CUTOFF)
    base_primes = np.flatnonzero(prime)
    series = cert.singular_series(prime)
    outer.MODEL_PANELS = 2048
    model = [outer.model_mass(k, base_primes) for k in range(1, max_shift+1)]
    strips = {k: model_strips(k, outer.model_series_ratio(k, base_primes))
              for k in range(first_strip, max_shift+1)}
    rows, increments = [], []
    for j in args.j:
        row, details = evaluate(j, args.moments_dir/f"pairs-{j}.txt", series, model, strips)
        rows.append(row)
        increments.extend(details)
        print(f"j={j} arithmetic cross [{row['arithmetic_cross_lo']}, {row['arithmetic_cross_hi']}], "
              f"continuous [{row['q_full_band_lo']}, {row['q_full_band_hi']}]", flush=True)
    write_table(args.output, rows)
    write_table(args.increments, increments)


if __name__ == "__main__":
    main()
