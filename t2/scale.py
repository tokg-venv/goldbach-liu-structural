#!/usr/bin/env python3
"""t2/scale.py -- AP reduction quantitative scale table (task-69).

Pure arithmetic: no project operator pipeline, no D_N, no characters.
Conventions: N even; phi=Euler totient; S_sing = 2*C2*prod_{p|N,p>2}(p-1)/(p-2)
(factor 2 stripped first, per h6/h7 fix); delta_N = sqrt(S_sing/N)*(log N)^{3/2}.
"""
from math import log, sqrt, prod

C2 = 0.6601618158468696  # twin prime constant


def S_sing(N: int) -> float:
    # strip all 2s, then multiply over ALL odd prime divisors (incl. large tail)
    m, ps = N, []
    while m % 2 == 0:
        m //= 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            ps.append(d)
            while m % d == 0:
                m //= d
        d += 2
    if m > 1:
        ps.append(m)
    return 2 * C2 * prod((p - 1) / (p - 2) for p in ps)


def phi(N: int) -> int:
    m, out = N, N
    d = 2
    while d * d <= N:
        if N % d == 0:
            while N % d == 0:
                N //= d
            out -= out // d
        d += 1
    if N > 1:
        out -= out // N
    return out


def delta(N: int) -> float:
    return sqrt(S_sing(N) / N) * log(N) ** 1.5


def table(N: int, bgs):
    phiN, SN, dN = phi(N), S_sing(N), delta(N)
    L = log(N)
    print(f"\n== N={N}  phi={phiN}  N/phi={N/phiN:.3f}  S_sing={SN:.6f}  delta_N={dN:.6f}")
    print(f"{'b_g':>10} {'theta':>8} {'delta_req':>12} {'delta_true':>12} {'ratio':>9} {'theta*?':>8}")
    for bg in bgs:
        x = bg * N
        theta = L / log(x) if bg > 1e-9 else float("inf")
        # delta_req: AP relative precision needed by the reduction
        #   |Theta_P| <= 2*delta*(N/phi)*||f||_1||g||_1 ; kappa <= b_g/gamma^2
        #   => delta <= gamma^2*delta_N*phi/(2*N*b_g).  Set 0.5*delta_N*phi/(N*b_g).
        d_req = 0.5 * dN * phiN / (N * bg)
        # intrinsic second-moment scale of the AP error (heuristic typical size)
        d_true = sqrt(phiN * log(x) / x)
        print(f"{bg:>10.3g} {theta:>8.3f} {d_req:>12.3e} {d_true:>12.3e} {d_true/d_req:>9.1f}")


if __name__ == "__main__":
    for N in (2986, 14002, 30030, 90014, 510510):
        table(N, [1.9, 5.0, 30.0, 300.0, 3e3, 3e4, 3e5, N ** 2])
