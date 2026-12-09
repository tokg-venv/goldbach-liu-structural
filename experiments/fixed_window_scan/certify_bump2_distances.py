#!/usr/bin/env python3
"""Enclose distinct-sample contractions on exact distance bands of the bump."""
from __future__ import annotations

import argparse
from pathlib import Path

from flint import arb, ctx
import numpy as np

from bump2_prime_pairs import sieve
from certify_bump2_centered_branches import EXPONENTS, PRODUCTS
from certify_bump2_joined_branches import emit_bounds, stored_interval
from certify_bump2_lag_bands import read_rows
from certify_bump2_moving_band import floor_fifth_root
from certify_bump2_outer_gaps import model_series_ratio
import certify_bump2_reverse_triangle as cert
from certify_bump2_shift_cross import write_table

CELLS = 8192
EDGES = (1, 2, 4, 6, 8)  # In eighths of the physical bump width 0.009.
COEFFICIENT_SCALE = 2**58
SCALE = 2**62
LAG_LABELS = ("diagonal", "0_to_1_8", "1_8_to_1_4")


def bump_polynomials():
    width = arb(9)/1000/(2*CELLS)
    step = arb(1)/(2*CELLS)
    cumulative = arb(0)
    bumps, primitives = [], []
    for i in range(CELLS):
        t = (2*i+1)*step
        y = [(1/t)*(-step/t)**r+(1/(1-t))*(step/(1-t))**r for r in range(6)]
        b = [(4-y[0]).exp()]
        for r in range(1, 6):
            b.append(-sum(k*y[k]*b[r-k] for k in range(1, r+1))/r)
        integral = [width*x/r for r, x in enumerate(b, start=1)]
        primitive = [cumulative-sum((-1)**r*x for r, x in enumerate(integral, start=1)), *integral]
        cumulative = sum(primitive)
        bumps.append(b)
        primitives.append(primitive)
    return bumps, primitives, cumulative


def coefficient(value):
    scaled = value*COEFFICIENT_SCALE
    integer = int(scaled.mid().floor().unique_fmpz())
    if abs(integer) >= 2**63 or not abs(scaled-integer) < 2:
        raise ArithmeticError("Uncertified fixed-point coefficient")
    return str(integer)


def prepare(directory):
    bumps, primitives, full = bump_polynomials()
    for j in EXPONENTS:
        N = cert.BASE*2**j
        K = floor_fifth_root(N)
        H = max(9, (K+1)//2)
        with (directory/f"coeff-{j}.txt").open("w", encoding="ascii") as stream:
            print(N, coefficient(full), file=stream)
            for h in range(H, 2*K):
                print(coefficient(arb(h).sqrt()), coefficient(arb(h*N).log()), file=stream)
            for i, (b, f) in enumerate(zip(bumps, primitives, strict=True)):
                mid = arb(1)/1000 + arb(9)*(2*i+1)/(2000*CELLS)
                print(" ".join(map(coefficient, [*b, *f, (N*mid).log()])), file=stream)


def model_moments(bumps, primitives, full):
    """Integrate the model pair densities by polynomial contraction."""
    width = arb(9)/1000/(2*CELLS)
    integrals = [2*width/(n+1) if n%2 == 0 else arb(0) for n in range(12)]
    zero = [arb(0)]*7
    cap = [full, *zero[1:]]
    result = []
    for edge in EDGES:
        offset = CELLS*edge//8
        total = arb(0)
        for i, b in enumerate(bumps):
            lo = primitives[i-offset] if i >= offset else zero
            hi = primitives[i+offset] if i+offset < CELLS else cap
            for r, (f, g) in enumerate(zip(lo, hi, strict=True)):
                total += (g-f)*sum(a*integrals[r+k] for k, a in enumerate(b) if (r+k)%2 == 0)
        radius = arb("1e-20")
        result.append((total-radius).union(total+radius))
    return result


def singular_series(prime):
    """Use zeta(2) and zeta(3) to bound the twin-prime product tail."""
    cutoff = len(prime)-1
    product = 1/((1-arb(1)/4)*arb(2).zeta()*((1-arb(1)/8)*arb(3).zeta())**2)
    for p in map(int, np.flatnonzero(prime[3:])+3):
        r = 1/arb(p)
        product *= (1-2*r)/((1-r)**2*(1-r**2)*(1-r**3)**2)
    radius = arb(100)/(3*cutoff**3)
    product *= (-radius).exp().union(radius.exp())
    factor = arb(2)
    for p in (3, 5, 7, 11, 13):
        factor *= arb(p-1)/(p-2)
    return factor*product


def scanned_moments(path, j, N, K):
    atoms, pairs = {}, {}
    with path.open(encoding="ascii") as stream:
        if stream.readline().split() != ["distances", str(j), str(N), str(K)]:
            raise ValueError(f"Invalid distance scan header in {path}")
        for line in stream:
            kind, *parts = line.split()
            if kind == "end":
                if stream.read().strip():
                    raise ValueError(f"Unexpected records after end in {path}")
                return atoms, pairs
            if kind == "A":
                h, sign, count, mass, *against = map(int, parts)
                if (h,sign) in atoms or len(against) != len(EDGES):
                    raise ValueError(f"Invalid atom record in {path}")
                atoms[h, sign] = (count, mass, against)
            elif kind == "R":
                lag, l, s, t, *contraction = map(int, parts)
                if (lag,l,s,t) in pairs or len(contraction) != len(EDGES):
                    raise ValueError(f"Invalid contraction record in {path}")
                pairs[lag, l, s, t] = contraction
            else:
                raise ValueError(f"Unexpected record {kind} in {path}")
    raise ValueError(f"Missing end marker in {path}")


def enclose(value, radius):
    return (value-radius).union(value+radius)


def evaluate(j, directory, base_primes, series, models, previous):
    N = cert.BASE*2**j
    K = floor_fifth_root(N)
    H = max(9, (K+1)//2)
    lh = (K+7)//8
    cutoffs = ((0, 0), (1, lh-1), (lh, (K+3)//4-1))
    atoms, pairs = scanned_moments(directory/f"distances-{j}.txt", j, N, K)
    if set(atoms) != {(h, s) for h in range(H, 2*K) for s in range(2)}:
        raise ValueError(f"Incomplete distance scan for j={j}")
    if set(pairs) != {(b,l,s,t) for b,(first,last) in enumerate(cutoffs) if first <= last
                      for l in range(H+first,2*K) for s in range(2) for t in range(2)}:
        raise ValueError(f"Incomplete contractions for j={j}")
    centers = {h: arb(h).sqrt()*model_series_ratio(h, base_primes) for h in range(H, 2*K)}
    weights = {h: sum(1/arb(K*k*k) for k in range(max(h, K), 2*K)) for h in centers}
    # The fixed-point rounding plus the uniform elementary-function remainder.
    atom_error = arb(1)/(2*SCALE)+arb("1e-11")/N
    model_error = arb("1e-15")
    mass = {(h, s): (arb(value)/SCALE, count*atom_error, [arb(x)/SCALE**2 for x in against])
            for (h, s), (count, value, against) in atoms.items()}
    estimates = {(b,s,t): [arb(0) for _ in EDGES] for b in range(3) for s in range(2) for t in range(2)}
    errors = {label: arb(0) for label in estimates}
    net = [[arb(0) for _ in EDGES] for _ in LAG_LABELS]
    net_error = [arb(0) for _ in LAG_LABELS]
    repeated = {label: arb(0) for label in estimates}
    repeated_error = {label: arb(0) for label in estimates}
    for (band, l, s, t), raw in pairs.items():
        first, last = cutoffs[band]
        hs = range(max(H,l-last), l-first+1)
        A, eA = (sum(mass[h,s][i] for h in hs) for i in (0,1))
        B, eB, againstB = mass[l,t]
        centerA, centerB = sum(centers[h] for h in hs), centers[l]
        eRaw = (A*eB+B*eA+eA*eB)/series**2
        eSmooth = (centerB*(eA*arb(9)/1000+(A+eA)*model_error)
                   +centerA*(eB*arb(9)/1000+(B+eB)*model_error))/series
        weight = (1 if band == 0 else 2)*(1 if s == t else -1)*weights[l]
        row = estimates[band,s,t]
        for i, x in enumerate(raw):
            againstA = sum(mass[h,s][2][i] for h in hs)
            atom_product = arb(x)/(SCALE**2*series**2)
            center = atom_product-(centerB*againstA+centerA*againstB[i])/series
            center += centerA*centerB*models[i]
            row[i] += weight*center
            net[band][i] += weight*atom_product
        repeated[band,s,t] += weight*(A*B-arb(raw[-1])/SCALE**2)/series**2
        repeated_error[band,s,t] += abs(weight)*eRaw
        errors[band,s,t] += abs(weight)*(eRaw+eSmooth)
        net_error[band] += abs(weight)*eRaw
    output = []
    for b, label in enumerate(LAG_LABELS):
        for i, edge in enumerate(EDGES):
            row = dict(j=j,K=K,lag=label,segment="band",
                       distance_lo_eighths=EDGES[i-1] if i else 0,distance_hi_eighths=edge)
            total = arb(0)
            for (s,t), name in zip(((0,0),(0,1),(1,0),(1,1)), PRODUCTS, strict=True):
                prefix = estimates[b,s,t]
                value = prefix[i]-(prefix[i-1] if i else 0)
                interval = enclose(value,(2 if i else 1)*errors[b,s,t])
                emit_bounds(row,name,interval)
                total += interval
            direct = enclose(net[b][i]-(net[b][i-1] if i else 0),(2 if i else 1)*net_error[b])
            emit_bounds(row,"net",total.intersection(direct))
            output.append(row)
        distinct = dict(j=j,K=K,lag=label,segment="distinct_total",distance_lo_eighths="",distance_hi_eighths="")
        removed = dict(distinct,segment="repeated_only")
        net_distinct = arb(0)
        net_repeated = arb(0)
        for (s,t), name in zip(((0,0),(0,1),(1,0),(1,1)), PRODUCTS, strict=True):
            first = enclose(estimates[b,s,t][-1],errors[b,s,t])
            second = enclose(repeated[b,s,t],repeated_error[b,s,t])
            if not (first+second).overlaps(stored_interval(previous[j,label],name)):
                raise ArithmeticError(f"Full contraction disagrees with earlier j={j} {label} {name}")
            emit_bounds(distinct,name,first)
            emit_bounds(removed,name,second)
            net_distinct += first
            net_repeated += second
        emit_bounds(distinct,"net",net_distinct.intersection(enclose(net[b][-1],net_error[b])))
        emit_bounds(removed,"net",net_repeated)
        output.extend((distinct,removed))
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--prepare", action="store_true")
    parser.add_argument("--output", type=Path, default=cert.DATA/"bump2_sample_distance.csv")
    args = parser.parse_args()
    ctx.prec = 128
    cert.DIGITS = 21
    if args.prepare:
        args.directory.mkdir(parents=True,exist_ok=True)
        prepare(args.directory)
        return
    prime, _ = sieve(1000000)
    base_primes = np.flatnonzero(prime)
    series = singular_series(prime)
    models = model_moments(*bump_polynomials())
    previous = {(int(row["j"]),row["range"]): row for row in read_rows(cert.DATA/"bump2_centered_branches.csv")}
    output = []
    for j in EXPONENTS:
        output.extend(evaluate(j,args.directory,base_primes,series,models,previous))
        print(f"Certified all hard distance bands at j={j}",flush=True)
    write_table(args.output,output)


if __name__ == "__main__":
    main()
