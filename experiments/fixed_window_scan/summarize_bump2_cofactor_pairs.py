#!/usr/bin/env python3
"""Rank fixed cofactors on j=8..15 and measure the untouched j=16..19 cross terms."""
import argparse
from collections import defaultdict
import csv
import math
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"
TRAIN = tuple(range(8, 16))
HOLDOUT = tuple(range(16, 20))


def moments(values, totals, block):
    count = len(block)
    diagonal = math.fsum(values[j]**2 for j in block)/count
    cross = math.fsum(values[j]*(totals[j] - values[j]) for j in block)/count
    rest = math.fsum((totals[j] - values[j])**2 for j in block)/count
    full = math.fsum(totals[j]**2 for j in block)/count
    projection = diagonal+cross
    lower = projection**2/diagonal if diagonal else 0.0
    return diagonal, cross, rest, full, projection, lower


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("--prime-pairs", type=Path)
    parser.add_argument("--output-dir", type=Path, default=DATA)
    args = parser.parse_args()
    totals = {}
    samples = defaultdict(dict)
    with args.scan.open(newline="") as source:
        for row in csv.DictReader(source):
            j, n, cutoff, a, b, count = (int(row[key]) for key in ("j", "N", "R", "a", "b", "terms"))
            value = float(row["net"])
            if n != 30030*2**j or not cutoff**7 <= n**3 < (cutoff+1)**7 or count < 0:
                raise ArithmeticError(f"Invalid scan row at j={j}, a={a}, b={b}")
            if (a,b) == (0,0):
                values = totals
            else:
                if max(a,b) > 256 or min(a,b) < 17 or math.gcd(a,b) != 1 or math.gcd(a*b,30030) != 1:
                    raise ArithmeticError(f"Invalid fixed pair {(a,b)}")
                values = samples[a,b]
            if j in values:
                raise ArithmeticError(f"Duplicated row at j={j}, a={a}, b={b}")
            values[j] = value
    if totals.keys() != set(range(20)) or any(values.keys() != totals.keys() for values in samples.values()):
        raise ArithmeticError("Expected one complete row series for every pair and the total")
    expected = {(a,b) for a in range(17,257) for b in range(17,257)
                if math.gcd(a,b) == 1 and math.gcd(a*b,30030) == 1}
    if samples.keys() != expected:
        raise ArithmeticError("Incomplete cofactor scan")

    ranking = sorted(samples, key=lambda pair: (-moments(samples[pair], totals, TRAIN)[0], pair))
    with (args.output_dir / "bump2_fixed_cofactor_ranking.csv").open("w", newline="") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["train_rank", "a", "b", "train_mean_square", "holdout_mean_square",
                         "holdout_cross", "holdout_rest_mean_square", "holdout_full_mean_square",
                         "holdout_projection", "holdout_projection_lower"])
        for i, pair in enumerate(ranking, 1):
            train_square = moments(samples[pair], totals, TRAIN)[0]
            holdout = moments(samples[pair], totals, HOLDOUT)
            writer.writerow([i, *pair, *(f"{value:.12e}" for value in (train_square, *holdout))])

    with (args.output_dir / "bump2_fixed_cofactor_top_points.csv").open("w", newline="") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["train_rank", "a", "b", "j", "Q", "total", "rest", "cross"])
        for i, pair in enumerate(ranking[:5], 1):
            for j in sorted(totals):
                q = samples[pair][j]
                total = totals[j]
                writer.writerow([i, *pair, j, *(f"{value:.12e}" for value in
                                 (q, total, total-q, q*(total-q)))])

    if args.prime_pairs is not None:
        direct = {}
        with args.prime_pairs.open(newline="") as source:
            for row in csv.DictReader(source):
                j = int(row["j"])
                if j in direct or int(row["N"]) != 30030*2**j:
                    raise ArithmeticError(f"Invalid direct prime-pair row at j={j}")
                direct[j] = float(row["net"])
        if direct.keys() != set(HOLDOUT):
            raise ArithmeticError("Expected one direct prime-pair row per holdout point")
        a,b = ranking[0]
        with (args.output_dir / "bump2_fixed_cofactor_direct_holdout.csv").open("w", newline="") as dest:
            writer = csv.writer(dest, lineterminator="\n")
            writer.writerow(["a", "b", "j", "Q", "reweighted_total", "direct_total",
                             "direct_minus_reweighted", "cross_with_direct_rest"])
            for j in HOLDOUT:
                q, total, exact = samples[a,b][j], totals[j], direct[j]
                writer.writerow([a, b, j, *(f"{value:.12e}" for value in
                                 (q, total, exact, exact-total, q*(exact-q)))])


if __name__ == "__main__":
    main()
