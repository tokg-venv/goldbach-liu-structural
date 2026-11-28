# Lean formalization of the elementary part of the paper

This directory holds a Lean 4 formalization of the parts of
*Band-limited collapse and structural bounds for the residual operator
in a conditional proof of Goldbach* that can be formalized without any
analytic or number-theoretic input.  Nothing here uses GRH, L-functions,
Hardy spaces or contour integration.

## What is proved

Section 6 of the paper decomposes the bilinear form as

    <T_N v_g, v_f> = (Lambda-sum) - (model sum),

and Remark 6.2 asserts that this is a *finite* sum, with a number of shifts
independent of N.  That assertion rests entirely on two support facts, both
of which are proved here (`src/Paper.lean`):

| Lemma | Content |
|---|---|
| `Separated` | the hypothesis `0 < a_f <= b_f < a_g <= b_g` |
| `plus_class_vanishes` | if `l > b_g - a_f`, no `u` in `[a_f,b_f]` has `u + l` in `[a_g,b_g]` |
| `minus_class_vanishes` | if `l > b_f + b_g`, no `u` in `[a_f,b_f]` has `l - u` in `[a_g,b_g]` |
| `plus_class_pos` | the `+`-class begins at `l >= 1` |
| `shifts_bdd_above` | every contributing shift satisfies `l <= max (b_g - a_f) (b_f + b_g)` |
| `J_integrand_eq_zero` | the integrand of the model kernel vanishes pointwise beyond the threshold |
| `J_eq_zero` | hence `J(k) = 0` for `k > max (b_g - a_f) (b_f + b_g)` |

The last one is the Lean form of Remark 6.2: the model sum is finite and its
length does not grow with `N`.

## What is *not* formalized, and why

The paper's main theorems -- the band-limited collapse (Theorems 3.1, 3.2),
the general matrix-element identity (Theorem 6.1) and the certified
violations of (R) (Theorem 7.1) -- are all conditional on `GRH(N)` and on
thirteen analytic propositions of Li--Liu.  Formalizing them would require
the theory of Hardy spaces on vertical strips, contour integration and
Mellin inversion at a level Mathlib does not yet provide.  No attempt is
made here to pretend otherwise.

## Reproducing

Requires Lean `v4.35.0` (see `lean-toolchain`) and Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.  The `lakefile.toml` points at
a local Mathlib checkout; adjust the `path` in the `require` clause to yours.

    lake build

This builds `Paper.olean` and checks all seven lemmas.
