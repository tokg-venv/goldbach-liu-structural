#!/usr/bin/env python3
"""Put the archived and extended scans on the same dyadic parity table."""
from collections import defaultdict
import csv
import math
from pathlib import Path
import sys


DATA = Path(__file__).resolve().parent / "data"


def read_rows(filename):
    with (DATA / filename).open(newline="") as source:
        return list(csv.DictReader(source))


def main():
    points = {int(row["j"]): (int(row["N"]), float(row["absolute_mass"]),
                              float(row["signed_actual"]), float(row["ab_gt_N_absolute_mass"]))
              for row in read_rows("bump2_inverse_parity_summary.csv")}
    extension = defaultdict(list)
    for row in read_rows("bump2_parity_extension.csv"):
        extension[int(row["j"])].append(row)

    expected = {(str(k), str(side)) for k in range(2, 6) for side in (1, -1)}
    for j, rows in extension.items():
        if len(rows) != len(expected) or {(row["k"], row["side"]) for row in rows} != expected:
            raise ArithmeticError(f"Incomplete or repeated branches at j={j}")
        n = 30030*2**j
        if j in points or any(int(row["N"]) != n for row in rows):
            raise ArithmeticError(f"Invalid dyadic point j={j}")
        mass = math.fsum(float(row["ab_le_N_absolute_mass"]) for row in rows)
        net = math.fsum(int(row["side"])*float(row["ab_le_N"]) for row in rows)
        high = math.fsum(float(row["ab_gt_N_absolute_mass"]) for row in rows)
        points[j] = (n, mass, net, high)

    if points.keys() != set(range(16)):
        raise ArithmeticError("Expected all exponents j=0 through 15")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["j", "j_parity", "N", "ab_le_N_absolute_mass", "scaled_correlation",
                     "ab_le_N_net", "ab_gt_N_absolute_mass", "margin"])
    for j, (n, mass, net, high) in sorted(points.items()):
        scaled = math.log(n)**2*net/mass
        writer.writerow([j, "odd" if j % 2 else "even", n,
                         *(f"{value:.12e}" for value in (mass, scaled, net, high, abs(net)-high))])


if __name__ == "__main__":
    main()
