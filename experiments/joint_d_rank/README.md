# Joint band + u-perp experiment

Baseline commit: bdec80a.

This directory records a reproducible numerical test of the following question:

> In a fixed frequency band near the threshold, can a negative-frequency-tail
> input orthogonal to the explicit direction u retain most of the
> cross-threshold norm of the full residual operator?  If yes, which of
> P, D, K carries the signed contribution on the maximizing vector?

The experiment only uses the already-computed T=20, dt=0.1 matrices.
It does not rebuild the operator unless a cache file is missing.

## Model and coordinates

The discrete model is the one in h10/core.py:

- s = [alpha + i t, beta + i t], t in [-T,T], step dt;
- alpha = 1/log N, beta = 1/8;
- M = M_P + M_D + M_K is the discretized T_N, with the Hardy weight
  (1+s)(1+conj s) already absorbed;
- B is the isometric admissible basis from h10/core.adm_basis:
  b_k = (e^{alpha xi_k} e^{i xi_k t}, e^{beta xi_k} e^{i xi_k t}) / norm.
  In this basis the Euclidean coefficient norm equals the Hardy norm.

For a modulus N:

    Q = projection onto {tau <= -log(N/2)},    G = I - Q.

The explicit direction is

    u(xi) = e^{xi} sqrt(e^{2 alpha xi} + e^{2 beta xi}),   xi <= -log(N/2),

normalized in coefficient space.  This is the Hardy-normalized version of
u_0 = e^tau from the continuous model.

For A > 1:

    E_A = projection onto [-A log N, -log(N/2)],

    F_A = E_A - (E_A u)(E_A u)^* / ||E_A u||^2,

so ran F_A is exactly "inside the band and orthogonal to u".

All singular values below are normalized by S(N).

## Matrix provenance

All six matrices are local caches; none of the .npz files is tracked by
git.  The first three happen to sit in h10/data on the reference machine; the
other three were generated on 2026-12-07 and are stored in the ignored local
cache/ directory.  A fresh checkout therefore has NONE of the six matrices and
will rebuild them on the first run (roughly 10-20 minutes total on the reference
machine; 40022/90014/90026 take about 220-280 s each).

| N | local cache | path |
|---:|---|---|
| 2986 | h10/data | h10/data/op_N2986_T20_dt0.1.npz |
| 14002 | h10/data | h10/data/op_N14002_T20_dt0.1.npz |
| 30030 | h10/data | h10/data/op_N30030_T20_dt0.1.npz |
| 40022 | experiment cache | experiments/joint_d_rank/cache/op_N40022_T20_dt0.1.npz |
| 90014 | experiment cache | experiments/joint_d_rank/cache/op_N90014_T20_dt0.1.npz |
| 90026 | experiment cache | experiments/joint_d_rank/cache/op_N90026_T20_dt0.1.npz |

The script validates each cache before use: it checks N, T, dt, and a SHA256
over the critical arrays (M, MP, MD, MK, ts, alpha, beta, nt, SN) against the
independent constants in EXPECTED_CONTENT_SHA256 and the published values in
data/summary.json.  A same-named but wrong cache is rejected, not recorded as a
new baseline.  If the arrays are absent, h10.core.build(N,T=20,dt=0.1) rebuilds
them.  File and content hashes are both listed in data/matrices.csv.

Run:

    .venv/bin/python experiments/joint_d_rank/joint_d_rank.py

Outputs:

- data/joint_d_rank.csv -- one row per (N,A), all metrics;
- data/matrices.csv -- matrix provenance and SHA256;
- data/summary.json -- model parameters, matrix paths and SHA256.

## Results: joint band + u-perp

s_remove_u is ||GMQ_u||/S with Q_u = I - u u^*, i.e. the cross-block after
removing only u.  s_A is ||GM F_A||/S.

| N | s_remove_u | s_A (A=1.5) | s_A (A=2) | A=2 / remove-u |
|---:|---:|---:|---:|---:|
| 2986 | 0.38856 | 0.33355 | 0.37473 | 96.4% |
| 14002 | 0.23388 | 0.20328 | 0.21099 | 90.2% |
| 30030 | 0.05872 | 0.05021 | 0.05358 | 91.2% |
| 40022 | 0.16925 | 0.16248 | 0.16737 | 98.9% |
| 90014 | 0.15252 | 0.14555 | 0.14878 | 97.5% |
| 90026 | 0.14131 | 0.13661 | 0.13897 | 98.3% |

So the joint restriction keeps 90.2%-98.9% of the remove-u cross-block norm at
A=2.  This is not the same as a separate optimal vector: F_A enforces both
constraints at once.

## Results: signed block contributions

Take the top singular pair y,x of GM F_A, so GM F_A y = s_A x and
(GM F_A)^* x = s_A y, and define

    c_j = Re <x, G M_j y> / S.

c_D is at most 2.44e-4 in absolute value over all six moduli (at A=1.5); at
A=2 the maximum is 2.19e-4.  c_P carries essentially the whole signal.

### Exact K elimination

Fix x and ask for the largest signal among v in ran F_A, ||v||=1, with the
complex pairing <x, B_K v> = 0.  With k = B_K^* x:

    sup |<x, B v>| / s_A = sqrt(1 - |<y,k>|^2 / ||k||^2)   (k != 0),

and the optimum is v = normalize(y - <k,y> k / ||k||^2).

| N | A=1.5 retention | A=2 retention | A=2 c_D | A=2 c_P | A=2 c_K |
|---:|---:|---:|---:|---:|---:|
| 2986 | 99.90% | 99.998% | -2.19e-4 | 0.37494 | ~0 |
| 14002 | 97.46% | 99.93% | -2.03e-5 | 0.21085 | ~0 |
| 30030 | 99.99% | 99.76% | -3.16e-5 | 0.05349 | ~0 |
| 40022 | 99.13% | 99.19% | -1.43e-4 | 0.16615 | ~0 |
| 90014 | 98.91% | 99.32% | +3.14e-5 | 0.14773 | ~0 |
| 90026 | 99.84% | 99.80% | -4.52e-5 | 0.13874 | ~0 |

The K pairing is exactly zero after projection by construction; the table's
c_K is numerical zero (~1e-18).  The important point is that eliminating K
exactly costs only 0.002%-2.5% of the joint signal, and c_D stays at the
1e-4 level on the new witness too.

## Interpretation

- The joint band + u-perp restriction leaves most of the cross-block norm.
- On the full-cross-block optimal pair, P is the dominant signed block.
- D's signed contribution is numerically zero (1e-4) on this witness,
  consistent with the continuous rank-one picture
  GD_N Q = <u_0, .> w_N.
- Exact K elimination is cheap: the signal remains 97.5%-99.998% of s_A.
- K still has a block norm comparable to P; "K is small on this witness" does
  NOT mean K can be dropped from a proof.  The next target is the P/K split on
  the P-orthogonal directions, not the top witness.

## Corrections recorded before saving

1. The physical window variable in the Riesz profile is e^{-tau}/N, not
   e^{tau}/N.  With g supported in (1/2, N^{A-1}), this variable is what sends
   the profile into the band [-A log N, -log(N/2)].
2. The "arithmetic sum minus continuous model" formula in
   WeightedGreenWindow.lean is the matrix element of the full residual
   operator T_N, not of P alone.  If it is labelled as the P contribution and
   K is then added separately, the model term is subtracted twice.
3. x,y above are the optimal directions of the full cross-block GM F_A, not
   of P or D alone.

## Next steps

- Save this experiment as the baseline for the next round.
- Exact-K elimination is done here; the window-construction route is now the
  preferred one, since avoiding K is cheap.
- Construct smooth separated Riesz windows with support (1/2, N^{A-1}), zero
  u_0-moment, and a model-moment constraint; use the existing Green
  variational formula.
- Independently formalize GD_N Q v = <u_0,v> w_N with the finite numerator
  n < N/2; the numerical c_D ~ 1e-4 supports this.
