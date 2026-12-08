#!/usr/bin/env python3
"""Freeze a three-pair projection using only j=8..15, then evaluate on j=16..19."""
import argparse
import csv
from itertools import combinations
import json
from pathlib import Path

import numpy as np


DATA = Path(__file__).resolve().parent / "data"
TRAIN = tuple(range(8, 16))
HOLDOUT = tuple(range(16, 20))
FOLDS = ((tuple(range(8, 12)), (12, 13)), (tuple(range(8, 14)), (14, 15)))
RIDGE = 0.25
BASELINE = (17, 41)


def load_groups(exponents):
    by_pair, totals = {}, {}
    with (DATA / "bump2_fixed_cofactor_top_points.csv").open(newline="") as source:
        for row in csv.DictReader(source):
            j = int(row["j"])
            if j not in exponents:
                continue
            pair = int(row["a"]), int(row["b"])
            values = by_pair.setdefault(pair, {})
            if j in values or totals.setdefault(j, float(row["total"])) != float(row["total"]):
                raise ArithmeticError(f"Inconsistent group rows at j={j}")
            values[j] = float(row["Q"])
    if len(by_pair) != 5 or BASELINE not in by_pair:
        raise ArithmeticError("Expected the previous five-pair training shortlist")
    if any(values.keys() != set(exponents) for values in by_pair.values()):
        raise ArithmeticError("Incomplete group series")
    return by_pair, totals


def load_direct(path, exponents, column):
    out = {}
    with path.open(newline="") as source:
        for row in csv.DictReader(source):
            j = int(row["j"])
            if j in out or j not in exponents or ("N" in row and int(row["N"]) != 30030*2**j):
                raise ArithmeticError(f"Invalid direct row at j={j}")
            out[j] = float(row[column])
    if out.keys() != set(exponents):
        raise ArithmeticError("Missing direct witness values")
    return out


def matrix(by_pair, pairs, block):
    return np.array([[by_pair[pair][j] for pair in pairs] for j in block])


def fit(by_pair, pairs, direct, block):
    features = matrix(by_pair, pairs, block)
    rms = np.sqrt(np.mean(features**2, axis=0))
    if np.any(rms == 0):
        raise ArithmeticError(f"Zero training feature for pairs {pairs} on {block}")
    scaled = features/rms
    target = np.array([direct[j] for j in block])
    coefficients = np.linalg.solve(scaled.T @ scaled/len(block) + RIDGE*np.eye(len(pairs)),
                                   scaled.T @ target/len(block))/rms
    return coefficients


def cosine(prediction, target):
    denominator = np.linalg.norm(prediction)*np.linalg.norm(target)
    return float(prediction @ target/denominator) if denominator else 0.0


def freeze(output):
    by_pair, _ = load_groups(TRAIN)
    direct = load_direct(DATA / "bump2_cofactor_projection_train.csv", TRAIN, "net")
    scores = []
    for pairs in combinations(sorted(by_pair), 3):
        fold_scores = []
        for train, validation in FOLDS:
            weights = fit(by_pair, pairs, direct, train)
            prediction = matrix(by_pair, pairs, validation) @ weights
            target = np.array([direct[j] for j in validation])
            fold_scores.append(cosine(prediction, target))
        scores.append((pairs, fold_scores))
    scores.sort(key=lambda item: (-min(item[1]), -sum(item[1]), item[0]))
    selected = scores[0][0]
    result = {
        "train": TRAIN,
        "folds": FOLDS,
        "ridge": RIDGE,
        "validation_score": "maximize the minimum signed cosine; break ties by mean then pair order",
        "candidates": [{"pairs": pairs, "fold_cosines": folds} for pairs, folds in scores],
        "group": {"pairs": selected, "weights": fit(by_pair, selected, direct, TRAIN).tolist()},
        "single": {"pairs": [BASELINE], "weights": fit(by_pair, [BASELINE], direct, TRAIN).tolist()},
    }
    output.write_text(json.dumps(result, indent=2) + "\n")


def evaluate(frozen, output_dir):
    models = json.loads(frozen.read_text())
    if tuple(models["train"]) != TRAIN:
        raise ArithmeticError("Frozen model must be fitted on j=8 through j=15")
    by_pair, totals = load_groups(HOLDOUT)
    direct = load_direct(DATA / "bump2_fixed_cofactor_direct_holdout.csv", HOLDOUT, "direct_total")
    point_rows, summaries = [], []
    for name in ("group", "single"):
        pairs = tuple(map(tuple, models[name]["pairs"]))
        weights = np.asarray(models[name]["weights"])
        size = 3 if name == "group" else 1
        if len(set(pairs)) != size or weights.shape != (size,) or not np.all(np.isfinite(weights)):
            raise ArithmeticError(f"Invalid frozen coefficients for {name}")
        if name == "single" and pairs != (BASELINE,):
            raise ArithmeticError("The single-pair comparator must be (17,41)")
        features = matrix(by_pair, pairs, HOLDOUT)
        active = features.sum(axis=1)
        weighted = features*weights
        g = weighted.sum(axis=1)
        b = np.array([totals[j] for j in HOLDOUT])
        a = np.array([direct[j] for j in HOLDOUT])

        # The same-pair and within-group summands use the original, unscaled
        # cofactor groups in B; the weights occur on the test direction G only.
        same = np.sum(weighted*features, axis=1)
        inside = np.sum(weighted*(active[:,None]-features), axis=1)
        outside = g*(b-active)
        error = g*(a-b)
        direct_projection = g*a
        if not np.allclose(same+inside+outside+error, direct_projection, rtol=1e-12, atol=1e-24):
            raise ArithmeticError("Projection terms do not reconstruct the direct product")
        for i, j in enumerate(HOLDOUT):
            point_rows.append([name, j, a[i], b[i], g[i], same[i], inside[i], outside[i],
                               error[i], direct_projection[i]])

        for start, stop in ((0, 4), (0, 2), (2, 4)):
            part = slice(start, stop)
            witness_square = np.mean(a[part]**2)
            test_square = np.mean(g[part]**2)
            product = np.mean(direct_projection[part])
            lower = product**2/test_square if test_square else 0.0
            fraction = lower/witness_square if witness_square else 0.0
            weighted_diagonal = np.mean(np.sum(weighted[part]**2, axis=1))
            summaries.append([name, HOLDOUT[start], HOLDOUT[stop-1], witness_square, test_square,
                              product, lower, fraction, cosine(g[part], a[part]),
                              np.mean(same[part]), np.mean(inside[part]), np.mean(outside[part]),
                              np.mean(error[part]), weighted_diagonal, test_square-weighted_diagonal])

    for filename, header, rows, labels in (
        ("bump2_cofactor_projection_points.csv",
         ["model", "j", "direct_witness", "reweighted_total", "test", "same_pair",
          "within_selected", "outside_selected", "reweighting_error", "direct_product"], point_rows, 2),
        ("bump2_cofactor_projection_holdout.csv",
         ["model", "first_j", "last_j", "direct_mean_square", "test_mean_square", "direct_projection",
          "projection_lower", "fraction_of_direct_mean_square", "signed_cosine", "same_pair",
          "within_selected", "outside_selected", "reweighting_error", "test_diagonal", "test_cross"],
         summaries, 3),
    ):
        with (output_dir / filename).open("w", newline="") as dest:
            writer = csv.writer(dest, lineterminator="\n")
            writer.writerow(header)
            for row in rows:
                writer.writerow([*row[:labels], *(f"{value:.12e}" for value in row[labels:])])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("freeze", "evaluate"))
    parser.add_argument("--frozen", type=Path, default=DATA / "bump2_cofactor_projection_frozen.json")
    parser.add_argument("--output-dir", type=Path, default=DATA)
    args = parser.parse_args()
    if args.stage == "freeze":
        freeze(args.frozen)
    else:
        evaluate(args.frozen, args.output_dir)


if __name__ == "__main__":
    main()
