# Joint optimization of the five bump windows at B=8.2

The family is `N = 30030 * 2^j` for `j = 0,...,9`, with
`alpha = 1/log(N)` and `beta = 1/8`. The output is a real linear
combination of the five existing smooth bumps in
[the fitted-window experiment](../smooth_window/smooth_window.py).
The input variable is `psi(u) = g(u)/sqrt(u)`, with piecewise-linear
elements and zero endpoint values on the full interval `[0.5, 8.2]`.
The input grid is the same as in the frozen-window scan.

Let `C` contain the five rows of the full arithmetic minus continuous
model functional. Let `M_g` be the input stiffness matrix and `D_f`
the diagonal matrix of squared Hardy norms of the individual bumps.
The bump supports have disjoint interiors. The squared joint score before
division by the singular series is the largest generalized eigenvalue of

```text
(C M_g^(-1) C^T) v = lambda D_f v.
```

The script solves the banded system for the five rows and diagonalizes
a five-dimensional symmetric generalized eigenproblem. It computes each
continuous model load by Gauss integration against the input hats on
each element. The arithmetic atoms use the shared B=8.2 row builder.

## Comparison columns

All scores are divided by the singular series `S(N)`.

- `q_joint` is the joint optimum with the full residual functional and no
  extra zero-model-moment constraint on the input.
- `q_frozen_free` keeps the fitted output coefficients and uses exactly
  the same input space, model quadrature and full residual functional
  as `q_joint`. Their ratio measures the effect of allowing the output to
  change within the span.
- `q_frozen_constrained` also imposes the zero-model-moment constraint
  using the element-integrated model row.
- `q_frozen_fe` uses the original model quadrature and constraint from the
  rebound diagnostic. It provides the requested comparison to the
  historical frozen-window score on every modulus.
- `f1` through `f5` give a maximizing output vector normalized in the
  Hardy norm. The largest coefficient in absolute value is chosen positive.

## Results

Over the ten points, the joint score is 1.06 to 2.40 times the frozen
free score. It goes from `1.48200e-2` at `j=0` to `7.37145e-4` at
`j=9`, a factor of about 20, with a rebound at `j=6`. At the final point
the historical frozen-window score is `3.43088e-4`.
The scan measures the five-bump output space on one family of moduli.

At `N=40022`, a direct SVD after whitening both norms matched the
generalized eigensolve. The historical frozen-window scores also match
the eight entries in the rebound diagnostic. Doubling the number of
fine grid intervals changed the joint score by `6.83e-6` relative at
`j=5` and `2.64e-6` relative at `j=9`.

[Ten-point comparison CSV](data/joint_output_doubling.csv) ·
[Gap rebound diagnostic](README_GAP_LOWER_BOUND.md#rebound-diagnostic) ·
[Joint rebound at j=6](README_JOINT_REBOUND.md)

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/joint_output_scan.py
```
