# Higher-shift contributions and deletion at j=10,11,12

The output is bump 2, the input interval is $[1/2,8.2]$, and all
scores and contributions are normalized by $\mathfrak S(N)$.
For each modulus the banded solve gives the unit optimal P1 input
for the sum of shifts 2–8. Every arithmetic term and signed model
term in the decomposition is evaluated on this same input. Their
sum equals the optimized score for shifts 2–8.

For each modulus the script removes the largest signed **net**
shift from this decomposition and optimizes the input again on
the same interval. The continuous certificate then encloses the
two independent optima for the retained shifts and for shift 1.
The positive lower bound is the certified lower endpoint for the
retained shifts minus the certified upper endpoint for shift 1.

| j | N | Removed shift | Original net contribution | Reoptimized P1 score | Strict continuous lower bound on q_remaining - q1 |
|---:|---:|---:|---:|---:|---:|
| 10 | 30750720 | 5 | 0.0000512383 | 0.000112093776 | 0.000087585501 |
| 11 | 61501440 | 3 | 0.0001387981 | 0.000103034345 | 0.000076918636 |
| 12 | 123002880 | 5 | 0.0001331775 | 0.000162413070 | 0.000145865220 |

The next largest net terms on the original optimizing inputs are
shift 2 at j=10 and 11, and shift 4 at j=12. At j=10 the score
increases after deletion and reoptimization. Comparing the certified
lower endpoint for the retained load with the [previous upper bound
for shifts 2–8](data/bump2_reverse_triangle_extension_certificate.csv)
also certifies this increase, by more than $7.84951\times10^{-7}$.

The shift choice is made on the P1 grid. Doubling the fine grid
preserved all three choices, with a largest absolute change of
$1.71\times10^{-9}$ among the 21 signed net contributions. The
[continuous error bounds](README_BUMP2_CONTINUOUS_CERTIFICATE.md)
assess the selected retained load directly. Positivity of this
comparison is a statement about the masked load. In a full-operator
witness, the deleted shift would still have to be accounted for or
annihilated by the input window.

[Signed arithmetic and model contributions](data/bump2_rest_shift_contributions.csv) ·
[Reoptimized scores and continuous bounds](data/bump2_rest_drop_certificate.csv)

Reproduce with NumPy, SciPy and python-flint 0.8.0 installed:

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/bump2_rest_ablation.py

## An isolated-window sufficient condition for a counterexample

For bump 2, the input supports of the signed loads lie in the
disjoint branch intervals $k\pm[0.001,0.01]$. Choose two disjoint
subintervals $I_0,I_1$ inside **one** such branch $J$ and write
$d\omega_N=du/W_N(u)$. Let $F_N$ be the cumulative load on $J$
of that branch, already divided by $\mathfrak S(N)$. The derivative
test

$$
\psi_N'= \frac{\mathbf 1_{I_0}}{\omega_N(I_0)W_N}
        - \frac{\mathbf 1_{I_1}}{\omega_N(I_1)W_N}
$$

has integral zero. Its primitive vanishes outside $J$, and the
physical input $g_N=\sqrt u\,\psi_N$ annihilates every other branch
by support. Integration by parts evaluates the normalized arithmetic
minus model pairing as the difference of the two weighted means of
$F_N$ up to sign. The squared input Hardy norm is
$(\omega_N(I_0)^{-1}+\omega_N(I_1)^{-1})/(2\pi)$.
The same lower bound is available as a supremum over smooth inputs
by energy-norm approximation within $J$.

For fixed intervals in the doubling family, the weights and the
output normalization are bounded above and away from zero. Thus
a uniform positive separation of those two weighted means along an
unbounded even subsequence suffices for a full-operator lower bound
and for the [negative-frequency test for S](../../lean/paper/src/LiLiuOneSided.lean).
The needed arithmetic statement is a nonvanishing normalized
two-prime discrepancy in an isolated branch after the singular-series
model is subtracted. The prefix estimate discussed in the
[reverse-triangle analysis](README_BUMP2_REVERSE_TRIANGLE.md#what-the-infinite-subsequence-argument-requires)
would force this fixed-window witness to decay if the normalized
prefix errors tend uniformly to zero.

The [isolated-branch scan](README_BUMP2_ISOLATED_BRANCH.md) directly
optimizes the continuous norm for these restricted inputs and
certifies the resulting bounds.
