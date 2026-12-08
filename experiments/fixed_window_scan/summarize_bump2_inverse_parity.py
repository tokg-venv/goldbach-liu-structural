#!/usr/bin/env python3
"""Reconcile the parity groups with the archived branches and summarize them."""
import csv
from collections import defaultdict
import math
from pathlib import Path
import sys


DATA = Path(__file__).resolve().parent / "data"


def read_rows(name):
    with (DATA / name).open(newline="") as source:
        return list(csv.DictReader(source))


def main():
    rows = read_rows("bump2_inverse_parity.csv")
    branches = defaultdict(list)
    exponents = defaultdict(list)
    for row in rows:
        side = str((-1)**int(row["t_parity"]))
        branches[row["j"], row["k"], side].append(row)
        exponents[int(row["j"])].append(row)
    references = {(row["j"], row["k"], row["side"]): row
                  for row in read_rows("bump2_residue_counts.csv") if row["points"] == "1"}
    if references.keys() != branches.keys():
        raise ArithmeticError("Parity groups do not cover the archived branches")
    for key, groups in branches.items():
        reference = references[key]
        if {row["mobius_product"] for row in groups} != {"1", "-1"} or len(groups) != 2:
            raise ArithmeticError(f"Missing or duplicated Möbius sign at {key}")
        if sum(int(row["occupied_pairs"]) for row in groups) != int(reference["occupied_pairs"]):
            raise ArithmeticError(f"Occupied-pair count does not match at {key}")
        for name in ("actual", "density", "discrepancy"):
            total = math.fsum(float(row["signed_" + name]) for row in groups)
            if abs(total - int(key[2])*float(reference[name])) > 2e-14:
                raise ArithmeticError(f"Branch {name} does not match at {key}")

    high = defaultdict(list)
    for row in read_rows("bump2_divisor_blocks.csv"):
        high[int(row["j"])].append(float(row["ab_gt_N_absolute_mass"]))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["j", "N", "absolute_mass", "signed_actual", "signed_discrepancy",
                     "relative_correlation", "parity_mean", "mobius_mean",
                     "marginal_product_mass", "covariance_mass", "ab_gt_N_absolute_mass",
                     "actual_margin"])
    for j, groups in sorted(exponents.items()):
        weights = [float(row["signed_actual"]) for row in groups]
        mass = math.fsum(map(abs, weights))
        net = math.fsum(weights)
        parity_mean = math.fsum((-1)**int(row["t_parity"])*abs(weight)
                                for row, weight in zip(groups, weights, strict=True))/mass
        mobius_mean = math.fsum(int(row["mobius_product"])*abs(weight)
                                for row, weight in zip(groups, weights, strict=True))/mass
        marginal = mass*parity_mean*mobius_mean
        discrepancy = math.fsum(float(row["signed_discrepancy"]) for row in groups)
        high_mass = math.fsum(high[j])
        writer.writerow([j, groups[0]["N"], *(f"{value:.12e}" for value in
                         (mass, net, discrepancy, net/mass, parity_mean, mobius_mean,
                          marginal, net-marginal, high_mass, abs(net)-high_mass))])


if __name__ == "__main__":
    main()
