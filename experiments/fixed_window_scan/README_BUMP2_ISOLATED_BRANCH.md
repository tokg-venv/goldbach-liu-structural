# Continuous optimization on an isolated input branch

The output is the second bump on $[1/1000,1/100]$ with $B=8.2$.
For each prescribed shift the input is supported on one of the
intervals

$$
J_+(k)=[k+1/1000,k+1/100],\qquad
J_-(k)=[k-1/100,k-1/1000].
$$

The other branches are disjoint from this interval. Their arithmetic
and model loads vanish on every input supported here. Thus a lower
bound on the normalized optimum on a branch is a lower bound for the
full continuous operator tested against this output bump.

## Branch comparison

The comparison denominator is the normalized continuous score for the
same output bump with input on the full interval $[1/2,8.2]$. The raw
score bounds below are in units of $10^{-6}$. The percentages are
outward-rounded for display.

| j | N | k | Positive branch | Negative branch | Positive retention | Negative retention |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 30750720 | 5 | (1.956360, 2.173803) | (2.359568, 2.580220) | 1.70–2.08% | 2.05–2.46% |
| 11 | 61501440 | 3 | (3.378832, 3.845405) | (2.364353, 2.827509) | 1.53–1.83% | 1.07–1.35% |
| 12 | 123002880 | 5 | (3.613716, 3.831030) | (1.287726, 1.493578) | 1.24–1.36% | 0.44–0.53% |

The score intervals separate the two branches at all three moduli.
The negative branch is larger at j=10 and the positive branch is
larger at j=11 and 12. Even the larger branch captures less than
2.46% of the corresponding full-window score.

The fixed branch for the backscan is the one with the largest
certified absolute lower bound among the six candidates, which
selects $J_+(5)$ at j=12. The resulting interval at j=0 is
$(5.7637557,5.8275453)\times10^{-5}$ and at j=12 is
$(3.613716,3.831030)\times10^{-6}$. The j=12 score rebounds from
j=11 but is between 15.0 and 16.2 times smaller than at j=0.
All thirteen sampled moduli have positive lower bounds for this
fixed branch. The backscan is finite, with its branch chosen from
the six comparisons above.

## Exact optimization and error bounds

Write $g(u)=\sqrt u\,\psi(u)$ with $\psi\in H^1_0(J)$. Let $F$ be
the cumulative signed arithmetic minus model load on $J$, divided
by $\mathfrak S(N)$. With $d\omega=du/W_N(u)$, the normalized
continuous optimum is

$$
q_J=\frac{\sqrt{2\pi}}{\|v_f\|}
      \left(\int_J (F-\bar F_J)^2\,d\omega\right)^{1/2},
\qquad
\bar F_J=\frac{\int_J F\,d\omega}{\int_J d\omega}.
$$

Indeed integration by parts gives the action $-\int_J F\psi'$.
The weighted Cauchy–Schwarz bound is attained up to normalization by
$\psi'=(\bar F_J-F)/W_N$, which integrates to zero on $J$.
Smooth inputs supported in the interior of $J$ approach this
optimum in the energy norm. In the original coordinate
$u=e^{-\tau}/N$, these inputs lie on the negative-frequency tail
of the [Hardy criterion](../../lean/paper/src/LiLiuOneSided.lean).

The [continuous certificate](README_BUMP2_CONTINUOUS_CERTIFICATE.md)
supplies the arithmetic atoms, singular-series bounds, output norm
enclosure and reciprocal-weight antiderivative. For an isolated
branch the step variance is integrated only on $J$. For each of the
$n=8192$ model panels, exact-mass transport to the midpoint bounds
the pointwise primitive error by the mass of at most half a panel.
Since the density is bounded by 3 in the physical coordinate, the
transport error in the weighted norm is at most
$3L\sqrt{\omega(J)}/(2n)$, where $L=9/1000$ is the branch length.
The total midpoint integration error in that norm is at most
$1250L\sqrt{\omega(J)}/(24n^2)$. Both are included in the reported
strict bounds. The retention bounds divide the two norm intervals
before applying their common output normalization.

All six branch intervals contain an independent P1 optimize-and-solve
check. Doubling the number of panels and increasing the prime-product
cutoff from 200000 to 400000 preserved the branch choice and gave
overlapping rigorous enclosures at every point.

[Six continuous comparisons](data/bump2_isolated_branch_comparison.csv) ·
[Fixed-branch backscan](data/bump2_isolated_branch_backscan.csv) ·
[Effect of joining the two branches](README_BUMP2_JOINED_BRANCHES.md)

Run the script with NumPy and python-flint 0.8.0 installed.

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_isolated_branch.py
