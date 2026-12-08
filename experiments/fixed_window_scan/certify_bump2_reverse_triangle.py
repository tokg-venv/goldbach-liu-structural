#!/usr/bin/env python3
"""Outward-rounded continuous Green bounds for bump 2 at j in {6, 8, 9}."""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal
from functools import cache
import math
from pathlib import Path

from flint import arb, ctx
import numpy as np

BASE = 30030
EXPONENTS = (6, 8, 9)
PANELS = 8192
PRIME_CUTOFF = 200000
DIGITS = 12
DATA = Path(__file__).resolve().parent / "data"


def sieve(limit):
    """Enumerate primes and the base prime of every nonprime prime power."""
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    root = math.isqrt(limit)
    for p in range(2, root + 1):
        if prime[p]:
            prime[p*p::p] = False
    powers = {}
    for p in map(int, np.flatnonzero(prime[:root + 1])):
        power = p * p
        while power <= limit:
            powers[power] = p
            power *= p
    return prime, powers


def singular_series(prime):
    """Enclose the common series of kN for these N and k from 1 to 8."""
    product = arb(1)
    for p in map(int, np.flatnonzero(prime[3:PRIME_CUTOFF + 1]) + 3):
        product *= 1 - arb(1) / (p - 1)**2
    # sum_{p > cutoff} (p-1)^(-2) <= 1/(cutoff-1).
    tail = (1 - arb(1) / (PRIME_CUTOFF - 1)).union(arb(1))
    factor = arb(2)
    for p in (3, 5, 7, 11, 13):
        factor *= arb(p - 1) / (p - 2)
    return factor * product * tail


@cache
def log_prime(p):
    return arb(p).log()


def bump(t):
    return (4 - 1 / (t * (1 - t))).exp()


def arithmetic_events(N, denominator, series, prime, powers):
    events = [[] for _ in range(8)]
    left, right = N // 1000 + 1, (N - 1) // 100
    candidates = [int(i) + left for i in np.flatnonzero(prime[left:right + 1])]
    candidates.extend(m for m in powers if left <= m <= right)
    grid_scale = denominator // N
    for m in candidates:
        if math.gcd(m, N) != 1:
            continue
        base = m if prime[m] else powers[m]
        t = arb(1000*m - N) / (9*N)
        mass = log_prime(base) * bump(t) / (N * series)
        for k in range(1, 9):
            for side in (1, -1):
                n = k * N + side * m
                other_base = n if prime[n] else powers.get(n)
                if other_base is not None:
                    weight = side * mass * log_prime(other_base) * (arb(n) / N).sqrt()
                    events[k - 1].append((n * grid_scale, weight))
    return events


def model_events(denominator):
    """Use midpoint masses for the normalized model density."""
    events = [[] for _ in range(8)]
    cell_denominator = 2000 * PANELS
    grid_scale = denominator // cell_denominator
    cell_width = arb(9) / (1000 * PANELS)
    for i in range(PANELS):
        odd = 2*i + 1
        x_numerator = 2*PANELS + 9*odd
        mass = cell_width * bump(arb(odd) / (2 * PANELS))
        for k in range(1, 9):
            for side in (1, -1):
                u_num = k*cell_denominator + side*x_numerator
                weight = -side * mass * (arb(u_num) / cell_denominator).sqrt()
                events[k - 1].append((u_num * grid_scale, weight))
    return events


def output_norm_sq(N, alpha, beta):
    """Integral of the Hardy norm density using interval ranges on panels."""
    a, length = arb(1) / 1000, arb(9) / 1000
    endpoint_bump = (arb(4) - PANELS).exp()
    endpoint_slope = PANELS**2 * endpoint_bump
    integral = arb(0)
    for i in range(PANELS):
        t = (arb(i) / PANELS).union(arb(i + 1) / PANELS)
        u = a + length*t
        x = N*u
        kappa = 1 / (x**(-2*alpha) + x**(-2*beta))
        if i in (0, PANELS - 1):
            v_max = endpoint_bump/2 + u*endpoint_slope/length
            integrand = arb(0).union(kappa * v_max**2)
        else:
            y = 1 / (t * (1 - t))
            f = (4 - y).exp()
            df_dt = f * (1 - 2*t) * y**2
            integrand = kappa * (f/2 - u*df_dt/length)**2
        integral += integrand
    return integral * length / (2 * arb.pi() * PANELS)


def step_norm(events, denominator, weight_tail, weight_total):
    """Integrate the centered step primitive at every exact jump position."""
    last_position = denominator // 2
    last_weight = weight_tail(arb(1)/2)
    cumulative, first, second = arb(0), arb(0), arb(0)
    end = 41 * denominator // 5
    for position, mass in sorted(events + [(end, arb(0))], key=lambda event: event[0]):
        if position != last_position:
            weight = weight_tail(arb(position) / denominator)
            cell_weight = last_weight - weight
            first += cell_weight * cumulative
            second += cell_weight * cumulative**2
            last_weight = weight
            last_position = position
        cumulative += mass
    variance = second - first**2 / weight_total
    if not variance > 0:
        raise ArithmeticError("The centered step variance was not enclosed away from zero")
    return variance.sqrt()


def model_errors(shifts, weight_tail, weight_total):
    """Bound the L2 errors from replacing exact model cell masses by midpoint atoms."""
    a, b = arb(1)/1000, arb(1)/100
    length = b - a
    support_weight = sum(
        weight_tail(k - b) - weight_tail(k - a) + weight_tail(k + a) - weight_tail(k + b)
        for k in shifts
    )
    # Pointwise primitive error at most one cell mass for exact-mass lumping.
    transport = 3 * length / PANELS * support_weight.sqrt()
    # The second t derivative of bump(t)*sqrt(k +/- (a+length*t)) is bounded by 1250.
    midpoint = 2 * len(shifts) * length * 1250 / (24 * PANELS**2) * weight_total.sqrt()
    return transport, midpoint


def decimal_endpoint(value, upper):
    """Display a strict outward decimal endpoint using exact integer rounding."""
    scaled = value * 10**DIGITS
    if upper:
        integer = int(scaled.upper().ceil().unique_fmpz()) + 1
    else:
        integer = int(scaled.lower().floor().unique_fmpz()) - 1
    whole, fraction = divmod(abs(integer), 10**DIGITS)
    return f"{'-' if integer < 0 else ''}{whole}.{fraction:0{DIGITS}d}"


def certify(j, prime, powers, series):
    N = BASE * 2**j
    alpha, beta = 1 / arb(N).log(), arb(1)/8
    denominator = math.lcm(N, 2000*PANELS, 10)
    arithmetic = arithmetic_events(N, denominator, series, prime, powers)
    model = model_events(denominator)
    exponents = (2 + 2*alpha, 2 + 2*beta)
    factors = (arb(N)**(-2*alpha) / exponents[0], arb(N)**(-2*beta) / exponents[1])

    def weight_tail(u):
        return factors[0] * u**(-exponents[0]) + factors[1] * u**(-exponents[1])

    weight_total = weight_tail(arb(1)/2) - weight_tail(arb(41)/5)
    f_norm_sq = output_norm_sq(N, alpha, beta)
    if not f_norm_sq > 0:
        raise ArithmeticError("The output Hardy norm was not enclosed away from zero")
    normalization = (2 * arb.pi() / f_norm_sq).sqrt()
    row = {"j": j, "N": N, "panels_per_branch": PANELS, "prime_product_cutoff": PRIME_CUTOFF}
    for label, shifts in (("q1", (1,)), ("q2_to_8", tuple(range(2, 9)))):
        events = []
        for k in shifts:
            events.extend(arithmetic[k - 1])
            events.extend(model[k - 1])
        norm = step_norm(events, denominator, weight_tail, weight_total)
        transport, midpoint = model_errors(shifts, weight_tail, weight_total)
        error = transport + midpoint
        score = normalization * (norm - error).union(norm + error)
        row[f"{label}_lo"] = decimal_endpoint(score, upper=False)
        row[f"{label}_hi"] = decimal_endpoint(score, upper=True)
        row[f"{label}_step_norm_lo"] = decimal_endpoint(norm, upper=False)
        row[f"{label}_step_norm_hi"] = decimal_endpoint(norm, upper=True)
        row[f"{label}_transport_error_hi"] = decimal_endpoint(transport, upper=True)
        row[f"{label}_midpoint_error_hi"] = decimal_endpoint(midpoint, upper=True)
    row["difference_lo"] = format(
        Decimal(row["q1_lo"]) - Decimal(row["q2_to_8_hi"]), f".{DIGITS}f",
    )
    row["f_norm_sq_lo"] = decimal_endpoint(f_norm_sq, upper=False)
    row["f_norm_sq_hi"] = decimal_endpoint(f_norm_sq, upper=True)
    row["singular_series_lo"] = decimal_endpoint(series, upper=False)
    row["singular_series_hi"] = decimal_endpoint(series, upper=True)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--j", type=int, choices=EXPONENTS, nargs="+", default=EXPONENTS)
    parser.add_argument("--output", type=Path,
                        default=DATA / "bump2_reverse_triangle_certificate.csv")
    args = parser.parse_args()
    ctx.prec = 128
    last_N = BASE * 2**max(args.j)
    limit = max(PRIME_CUTOFF, 8*last_N + last_N//100)
    prime, powers = sieve(limit)
    series = singular_series(prime)
    rows = []
    for j in args.j:
        row = certify(j, prime, powers, series)
        rows.append(row)
        print(f"j={j} q1 > {row['q1_lo']} q2:8 < {row['q2_to_8_hi']} "
              f"difference > {row['difference_lo']}", flush=True)
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
