# The j=6 rebound in the five-bump scan

The diagnostic keeps the full input interval `[0.5,8.2]`, the five bump
supports and the grid from the joint scan. It uses the full arithmetic
minus model functional with no extra model-moment constraint. The
moduli are `N = 30030 * 2^j` for `j=5,6,7`.

## Output windows

Because the bumps have disjoint interiors, the squared Hardy norm
share of bump `i` is its squared coefficient times its squared Hardy
norm, divided by the squared Hardy norm of the whole output.

| j | Bump 1 | Bump 2 | Bump 3 | Bump 4 | Bump 5 |
|---:|---:|---:|---:|---:|---:|
| 5 | 95.85% | 1.16% | 0.33% | 0.52% | 2.13% |
| 6 | 1.63% | 92.75% | 0.74% | 4.69% | 0.19% |
| 7 | 81.13% | 5.41% | 3.39% | 9.31% | 0.76% |

## Exchanging the windows

Each column fixes the bump coefficients of the source optimum in the
common physical coordinate. On the target modulus the script
renormalizes the output in the target Hardy norm and optimizes the
input over the target grid. Let `q[t,s]` denote the result divided
by the target singular series.

| Target j | Source 5 | Source 6 | Source 7 |
|---:|---:|---:|---:|
| 5 | 0.00194709 | 0.00095654 | 0.00172915 |
| 6 | 0.00117944 | 0.00306296 | 0.00157536 |
| 7 | 0.00130302 | 0.00105629 | 0.00139544 |

The net rebound is `q[6,6] - q[5,5] = +1.11587e-3`. Holding the
old output fixed while changing the modulus gives
`q[6,5] - q[5,5] = -7.67647e-4`. Then exchanging the window at the new
modulus gives `q[6,6] - q[6,5] = +1.88352e-3`, or 168.8% of the net
rebound along that path.

Exchanging the window at the old modulus gives
`q[5,6] - q[5,5] = -9.90548e-4`. Averaging the window effects along
the two paths gives `+4.46487e-4`, or 40.0% of the net rise. Both
paths quantify the interaction between the modulus and the output
window. The old window loses score when transported to `j=6`.

## Signed shift contributions

For each modulus the two normalized windows are fixed at its own
joint optimum. The input is obtained by applying the inverse stiffness
matrix to the full load of the optimal output, then normalizing it in
the input norm. Each shift pairs the same two windows against the
arithmetic row and the signed model row. Summing the two columns gives
the full signed contribution. Summing across the eight shifts gives
the joint score.

At `j=6`, shift `k=1` contributes `+2.23629e-3`, about 73.0% of the
joint score. Its increase from `j=5` is `+1.87926e-3`. The largest
offsets are `k=3` with `-6.57701e-4` and `k=2` with `-3.38046e-4`.
At `j=5` the largest contribution is `k=3`. At `j=7` it is `k=2`.

The three diagonal scores reproduce the joint doubling scan. The
squared norm shares sum to one and the eight signed contributions
sum to the diagonal score for each modulus. With 8001 fine grid nodes
per patch, the largest relative change among the nine cross scores
was `3.28e-5`, and the largest absolute change among the signed shift
totals was `1.60e-8`.

[Hardy norm shares](data/j6_output_shares.csv) ·
[Cross scores](data/j6_cross_windows.csv) ·
[Signed contributions](data/j6_shift_contributions.csv)

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/joint_rebound.py
```

## First-shift ablation

The ablation uses the same `B=8.2` problem at `j=5,6,7`. Each selected
shift contributes its arithmetic and signed model rows together. For
each selection the script optimizes the input separately with the
second bump fixed and with all five bumps available. The input uses
the full interval and the output and input norms match the joint scan.

Scores below are in units of `1e-3` after division by the singular series.

| j | Selection | Fixed bump 2 | Five-bump optimum |
|---:|---|---:|---:|
| 5 | All shifts | 0.953998 | 1.947090 |
| 5 | Only k=1 | 0.344951 | 0.969191 |
| 5 | Shifts 2–8 | 0.967291 | 1.762935 |
| 6 | All shifts | 2.954784 | 3.062964 |
| 6 | Only k=1 | 2.436668 | 2.516107 |
| 6 | Shifts 2–8 | 1.327017 | 1.431189 |
| 7 | All shifts | 0.937587 | 1.395444 |
| 7 | Only k=1 | 0.364245 | 0.754555 |
| 7 | Shifts 2–8 | 0.994323 | 1.199724 |

At `j=6`, bump 2 with only `k=1` reaches 79.6% of the all-shift
five-bump score and 96.8% of the first-shift five-bump score. With
shifts 2–8, the five-bump score falls by 18.8% from `j=5` to `j=6`.
The fixed second bump still has a smaller local peak at `j=6`.

For fixed bump 2, the all-shift input Riesz vector is the sum of the
first-shift vector and the vector for shifts 2–8. Their cosine from the
three independently optimized norms is `-0.217`, `+0.160`, and
`-0.334` at `j=5,6,7`. At `j=6` the two vectors therefore also have
a positive cross term. The reverse triangle inequality gives a
full-score lower bound of `2.436668e-3 - 1.327017e-3 = 1.109650e-3` there
within the computed model. An asymptotic lower bound by this argument
would require a uniform positive gap on an infinite family and a
connection to the continuous Hardy operator.

The all-shift results reproduce the preceding scan. All retained
arithmetic and model contributions were evaluated on the optimum
for their own selection and sum to its score. Doubling the fine mesh
changed each of the 18 scores by less than `1.76e-4` relative.

[Scores and coefficients](data/j6_shift_ablation.csv) ·
[Signed contributions for each selection](data/j6_shift_ablation_contributions.csv)

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/joint_shift_ablation.py
```

The [fixed-bump reverse-triangle scan](README_BUMP2_REVERSE_TRIANGLE.md)
tracks the signed norm difference across the entire doubling sequence.
