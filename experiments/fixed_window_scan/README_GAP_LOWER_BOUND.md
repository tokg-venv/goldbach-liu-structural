# Green lower bound on the gaps between shift supports

Freeze the five-bump output window and take the input interval to be
`[0.5, 8.2]`. The arithmetic and model loads act on
`psi(u) = g(u) / sqrt(u)`. Each shift group `k` has support in
`[k-0.1, k+0.1]`, so its cumulative source is constant on the gaps.
The cumulative masses `F_ar` and `F_md` start at zero and increase by the
signed sum of the entries of each load row.

The regression uses nine gaps. These are `[0.5, 0.9]`,
`[k+0.1, k+0.9]` for `k=1,...,7`, and `[8.1, 8.2]`.
The weight `w_I` of gap `I` is the integral of `1/W_N` over `I`, evaluated
with its elementary antiderivative:

```text
int_a^b du/W_N(u) = sum_{p in {alpha,beta}}
                    N^(-2p) * (a^(-2-2p) - b^(-2-2p)) / (2+2p).
```

The normalized bound is

```text
q_gap^2 = 2*pi / (||v_f||^2 * S(N)^2)
        * min_{a,b} sum_I w_I * (F_ar(I) - a - b*F_md(I))^2.
```

The first gap contributes `w_I * a^2` because both cumulative masses are
zero there. Restricting the continuous residual integral to the gaps gives
a lower bound for the fixed-window optimum. The numerical evaluation
uses floating-point arithmetic and the same model quadrature as the
finite-element scan.

## Calibration

| N | q_gap | q_fe | q_gap / q_fe |
|---:|---:|---:|---:|
| 40022 | 0.01766304946808 | 0.03261790942725 | 54.15% |
| 30030 | 0.00558936062004 | 0.00900145523470 | 62.09% |
| 60060 | 0.00474443518840 | 0.00571173379767 | 83.06% |
| 100002 | 0.00394289571542 | 0.00541231040378 | 72.85% |

The CSV contains the calibration scores. The JSON also records the gap
weights, cumulative masses and fitted coefficients.
[Calibration CSV](data/gap_lower_bound.csv) ·
[Calibration JSON](data/gap_lower_bound.json)

## Doubling scan

The scan uses `N = 30030 * 2^j` for `j = 0,...,9`. The singular series
`S(N)` is constant along this sequence because the odd prime divisors
stay fixed. The script reuses one von Mangoldt sieve up to the largest
argument in the scan. [Doubling CSV](data/gap_doubling.csv)

The bound falls from `5.58936e-3` at `N=30030` to `1.86392e-4` at
`N=15375360`, about a factor of 30. It increases at `j=3,5,7` relative to
the preceding point. These ten values describe the fixed-window lower
bound over the sampled range. The asymptotic question for (S) remains open.

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/gap_lower_bound.py --doublings 9
```

Omit `--doublings` to regenerate only the calibration CSV and JSON.

## Rebound diagnostic

The diagnostic compares the gap score with the full-interval P1 score for
the frozen output window and the original zero-model-moment constraint.
It computes the full norm from the cumulative nodal loads and the inverse
edge conductances of the one-dimensional stiffness matrix. The four
original calibration points check both norms. The eight computed gap
scores also match their entries in the doubling CSV.

From `j=4` to `j=5`, the gap score rises from `7.72976e-4` to
`1.52426e-3`, while the full-interval score falls from `2.59328e-3` to
`1.74885e-3`. The gap `[2.1, 2.9]` contributes about 55% of the net
increase in the squared gap score. The group with the largest positive
arithmetic contribution is `k=3`.

The model column stays fixed along this family. For the arithmetic
contribution to each rebound, change the arithmetic source once in the
old metric and once in the new metric, then average the two differences.
The metric combines the gap weights and the output normalization.
Expanding the difference of squares against the residual sum gives an
additive contribution for each shift mass.

[Full-interval scores](data/rebound_fixed_window.csv) ·
[Gap residuals](data/rebound_by_gap.csv) ·
[Shift contributions](data/rebound_shifts.csv)

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/rebound_diagnostic.py
```

See [the joint output-window scan](README_JOINT_OUTPUT.md) for the
full bilinear optimization over the five bump functions.
