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

| N | Q | Q/S | s_A (discrete) | (Q/S)/s_A |
|---:|---:|---:|---:|---:|
| 90014 | 0.000532443 | 0.000403258 | 0.148784 | 0.002710 |
| 90026 | 0.000463665 | 0.000351167 | 0.138971 | 0.002527 |

The fixed f retains only 0.25%-0.27% of the discrete optimal normalized signal.
This is a very large loss, not a few percent.

## Interpretation

- One fixed smooth output window supported in (0,1/2) does not capture the
  arithmetic signal: the optimal x_N is strongly N-dependent.
- The next object to study is therefore the N-dependence of the output window
  (how x_N changes shape/support with N), not a single fixed-window arithmetic
  sum.
- This is consistent with the earlier observation that D is a cancellation
  direction and the surviving cross-block is P-dominated: the P contribution
  is not carried by an arbitrary fixed smooth f.

## Caveats

- Q is computed from the Green/arithmetic-model identity, not from the
  discretized M; it is a numerical value, not a Lean theorem.
- f is a smooth bump with support [1/20,1/10].  A fixed f with a different
  support or shape is a different experiment; this result shows that this
  natural fixed choice loses almost everything, not that every conceivable
  fixed f must lose.
- The model-moment constraint J=0 is imposed through the Green constraint
  basis in h2/d/opt_g.py.
