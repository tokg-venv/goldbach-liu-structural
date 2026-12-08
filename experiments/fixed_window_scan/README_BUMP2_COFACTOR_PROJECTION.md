# A frozen group of complementary divisor pairs

The experiment uses the [five-pair training shortlist](README_BUMP2_FIXED_COFACTOR_SCAN.md)
from the reweighted complementary-divisor sum. Write $Q_i(N)$
for a shortlisted pair, $B_N$ for the full reweighted sum and
$\mathcal A_N$ for the directly computed original prime-pair
witness. All scores for choosing the group and fitting the
weights use $j=8,\ldots,15$ with the
[direct training values](data/bump2_cofactor_projection_train.csv).
The holdout $j=16,\ldots,19$ uses the
[archived direct values](data/bump2_fixed_cofactor_direct_holdout.csv),
including prime powers as in the original von Mangoldt weights.

## Selection and frozen weights

Screen the ten three-pair subsets of the existing five. In
each training fold, divide each feature by its RMS on the
fitting part. Fit the direct witness with zero intercept and
ridge penalty $0.25$ on the squared norm of the standardized
coefficients, using mean squared loss. Fit on $8$–$11$ and
validate on $12$–$13$, then fit on $8$–$13$ and validate on
$14$–$15$. Rank groups by their smaller **signed cosine** across
the two validations, breaking ties by the mean cosine and then
the pair order. Refit the chosen group on all eight training
points. Fit the one-pair comparator in the same way, using
$(17,41)$ as its only feature.

The chosen group and the fitted weights on the unscaled $Q_i$
are $(17,31)$ with $-12.23958472485$, $(23,19)$ with
$-1.30601823299$, and $(23,47)$ with $+1.78253581857$. The
single-pair coefficient is $+3.34571563780$. The chosen group's
validation cosines are already both negative, $-0.766$ and
$-0.525$. The selection rule picks the best worst-fold score
among these candidates, and does not impose a positive-score
threshold. The [frozen file](data/bump2_cofactor_projection_frozen.json)
records all ten fold-score pairs and both sets of weights.

## Direct holdout projection

For the frozen test $G_N=\sum_i w_iQ_i(N)$, the projection
lower bound on a block is

$$
L=\frac{\langle\mathcal A_NG_N\rangle^2}{\langle G_N^2\rangle}
\le \langle\mathcal A_N^2\rangle.
$$

The brackets denote simple averages over the exponents in the
block. The weights are the same in both holdout halves and in
the full holdout. The inner products use the direct witness.

| Exponents | Three-pair lower bound | Fraction of direct mean square | $(17,41)$ lower bound | Fraction of direct mean square |
|---|---:|---:|---:|---:|
| 16–19 | $2.55027\times10^{-11}$ | $5.804\%$ | $3.70712\times10^{-11}$ | $8.436\%$ |
| 16–17 | $4.91362\times10^{-11}$ | $6.514\%$ | $9.90514\times10^{-11}$ | $13.131\%$ |
| 18–19 | $2.25345\times10^{-12}$ | $1.810\%$ | $1.11783\times10^{-14}$ | $0.00898\%$ |

The group retains more of the direct energy in the weaker of
the two sampled halves. The full four-point projection bound
is smaller than the single-pair bound by about $31\%$. The
signed cosines for the group in the two halves are $-0.2552$
and $-0.1345$, versus $-0.3624$ and $-0.00948$ for the single
pair. The bound squares the projection, so a negative
alignment is admissible. These comparisons apply to the four
sampled points and do not establish a late-block bound.

## Cross terms and reweighting error

Let $U_N=\sum_i Q_i(N)$ sum the selected groups with their
original unit weights. For the numerator, the actual
reweighted total is $B_N$, so split the projection as

$$
\mathcal A_NG_N=
\underbrace{\sum_i w_iQ_i^2}_{\text{same pair}}+
\underbrace{\sum_{i\ne l}w_iQ_iQ_l}_{\text{within selection}}+
\underbrace{G_N(B_N-U_N)}_{\text{other groups}}+
\underbrace{G_N(\mathcal A_N-B_N)}_{\text{reweighting error}}.
$$

The fitted weights appear only in the test $G_N$; $U_N$ keeps
the actual selected terms of $B_N$. The finite difference
between the two witnesses is its own numerator term. The
denominator has its own decomposition
$G_N^2=\sum_iw_i^2Q_i^2+\sum_{i\ne l}w_iw_lQ_iQ_l$.

| Average over $j=16,\ldots,19$ | Three-pair direction | Single-pair direction |
|---|---:|---:|
| Same pair | $-2.61578\times10^{-13}$ | $+8.43984\times10^{-14}$ |
| Within selection | $-2.62995\times10^{-13}$ | $0$ |
| Other groups | $-2.16279\times10^{-11}$ | $+6.83594\times10^{-12}$ |
| Reweighting error | $+1.31788\times10^{-11}$ | $-1.01557\times10^{-11}$ |
| Direct projection | $-8.97364\times10^{-12}$ | $-3.23541\times10^{-12}$ |

For the group, the interactions inside the selection are
small on the scale of the numerator. The other groups supply
the largest component, and the reweighting error offsets
about $59.5\%$ of the magnitude of the reweighted projection.
For the single pair the error reverses the sign. In the group
denominator the weighted diagonal is $3.37469\times10^{-12}$
and the mutual cross term is $-2.17129\times10^{-13}$.

## Reproduction

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  experiments/fixed_window_scan/analyze_bump2_parity_extension.cpp \
  -o /tmp/goldbach-cofactor-projection
/tmp/goldbach-cofactor-projection --prime-pairs 8 15 262144 \
  > experiments/fixed_window_scan/data/bump2_cofactor_projection_train.csv
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/project_bump2_cofactor_group.py freeze
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/project_bump2_cofactor_group.py evaluate
```

The two stages are separate. The freeze stage uses only the
training rows and the direct training file; evaluation reads
the frozen file and does not fit any coefficients. The
[holdout summary](data/bump2_cofactor_projection_holdout.csv)
and [pointwise decomposition](data/bump2_cofactor_projection_points.csv)
record all the terms. These are floating-point comparisons on
the finite holdout, with the archived singular-series midpoint.
Removing the holdout data entirely reproduces the frozen file
byte for byte. The five direct training values at $j=8,\ldots,12$
lie inside the archived signed-count certificates.
