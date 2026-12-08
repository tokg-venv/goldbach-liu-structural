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
