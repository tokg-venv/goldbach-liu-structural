# Fixed output window, Green-optimal input

Baseline: commit 781fa82 (the joint band + u-perp experiment).

Question: replace the N-dependent discrete optimal left singular vector x_N by
one explicit smooth output window f supported in (0,1/2), then optimize the
input g in (1/2,N) under the zero-model-moment constraint.  How much of the
normalized matrix element survives?

## Setup

- f(u) = bump_b(Nu, M, 2M), M = N/20, so supp f = [1/20, 1/10] is fixed for all
  N (the same smooth bump profile).
- g is supported in [1/2, 1] in u units, i.e. [N/2, N] physical.
- The Green optimum is the exact identity in h2/d/opt_g.py:
  |<T v_g, v_f>|/(||v_g|| ||v_f||) maximized over g with J(g)=0 (zero model
  moment), using the Green kernel of -d/du(W d/du).
- alpha = 1/log N, beta = 1/8, T = 20, dt = 0.1.
- Q/S is the normalized matrix element; s_A is the A=2 joint band + u-perp
  discrete cross-block from experiments/joint_d_rank/data/joint_d_rank.csv.

Run:

    .venv/bin/python experiments/fixed_window/fixed_window.py

## Result

| N | g in [0.5,1] | g in [0.5,1.2] | g in [0.5,1.89] |
|---:|---:|---:|---:|
| 90014 Q/S | 0.000403258 | 0.000763730 | 0.001174813 |
| 90026 Q/S | 0.000351167 | 0.000434424 | 0.000471561 |

Relative to the discrete s_A, these are 0.25%-0.27% (g upper 1), 0.31%-0.51%
(g upper 1.2), and 0.34%-0.79% (g upper 1.89).  Expanding the input support
raises the signal by a factor 1.34-2.91, but it remains two orders of magnitude
below s_A.

## Interpretation

- The fixed bump f is weak on these tests; the comparison is further affected by
  the restricted g support [1/2,1] (whereas A=2 allows [1/2,N]), by using the
  Green/arithmetic-model identity instead of the discrete M, and by imposing
  J(g)=0.  The table therefore measures "this bump with this restricted g", not
  a general statement that the optimal output direction is strongly N-dependent.
- A separate cross-transport experiment (../output_transport/README.md) gives
  x_90014/x_90026 overlap 0.725 and retains 75% of the signal when one output
  direction is borrowed by the other.  The leading output spaces have partial
  overlap; rotation inside a common space is a hypothesis, not established by
  two adjacent moduli.
- Direct Riesz-window measurement (../smooth_window/README.md) shows that this
  old bump has projection only 0.071-0.079 on the leading three output
  directions; its weakness is explained by near orthogonality, not only by the
  restricted g support.
- Next: enlarge the real smooth window family using the smooth_window/ result
  rather than guessing another isolated bump.

## Caveats

- Q is computed from the Green/arithmetic-model identity, not from the
  discretized M; it is a numerical value, not a Lean theorem.
- f is a smooth bump with support [1/20,1/10].  A fixed f with a different
  support or shape is a different experiment; this result shows that this
  natural fixed choice loses almost everything, not that every conceivable
  fixed f must lose.
- The g-upper 1.89 value uses the single-shift formula in h2/d/opt_g.py; its
  validity requires the upper endpoint below 1.9, and extending to u=N would
  need higher shifts.
- The model-moment constraint J=0 is imposed through the Green constraint
  basis in h2/d/opt_g.py.
