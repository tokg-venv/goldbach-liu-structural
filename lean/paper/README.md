# Lean formalization of the elementary part of the paper

Lean 4 + Mathlib formalization of the parts of
*Band-limited collapse and structural bounds for the residual operator
in a conditional proof of Goldbach* that need no analytic or
number-theoretic input.  Nothing here uses GRH, L-functions, Hardy spaces
or contour integration.

22 declarations, 342 lines, `lake build` passes with no `sorry` and no
axioms beyond Lean's own kernel.

## Support ranges and the finiteness of the shift range (section 6, Remark 6.2)

| Lemma | Content |
|---|---|
| `Separated` | the hypothesis `0 < a_f <= b_f < a_g <= b_g` |
| `plus_class_vanishes` | if `l > b_g - a_f`, no `u` in `[a_f,b_f]` has `u + l` in `[a_g,b_g]` |
| `minus_class_vanishes` | if `l > b_f + b_g`, no `u` in `[a_f,b_f]` has `l - u` in `[a_g,b_g]` |
| `plus_class_pos` | the `+`-class begins at `l >= 1` |
| `shifts_bdd_above` | every contributing shift satisfies `l <= max (b_g - a_f) (b_f + b_g)` |
| `J_integrand_eq_zero` | the model kernel's integrand vanishes pointwise beyond the threshold |
| `J_eq_zero` | hence `J(k) = 0` for `k > max (b_g - a_f) (b_f + b_g)` |

## The threshold Theta (section 9.7)

| Lemma | Content |
|---|---|
| `eta_mul_one_sub_le` | `eta * (1 - eta) <= 1/4` for every real `eta` |
| `Theta` | the threshold `1 / (2 * sqrt (eta * (1 - eta)))` |
| `Theta_ge_one` | `Theta >= 1` on `(0,1)`: the tightest form of (S) is `cbar <= 1` |
| `Theta_half` | the minimum `1` is attained at `eta = 1/2` |

## The variational step (section 5)

| Lemma | Content |
|---|---|
| `norm_ge_bilinear` | `|<T v, v>| <= ||T|| * ||v||^2` |

## Counting in the linear regime (section 3.1, Proposition 3.5)

With `X = exp(Xi)` and `P` the set of pairs `1 <= m,n <= X`,
`n = +- m (mod N)`, `m != n`, `gcd(mn,N) = 1`:

| Lemma | Content |
|---|---|
| `plus_class_empty_of_lt` | if `X < N`, distinct `m, n <= X` are never congruent mod `N` |
| `minus_class_eq` | if `X < N` and `N | m + n`, then `m + n = N` |
| `no_admissible_pair_of_two_mul_le` | if `2X <= N` there is no admissible pair: the count is `0` at `s = 0` |

## What is *not* formalized, and why

The paper's main theorems -- the band-limited collapse (Theorems 3.1, 3.2),
the general matrix-element identity (Theorem 6.1) and the certified
violations of (R) (Theorem 7.1) -- are conditional on `GRH(N)` and on
thirteen analytic propositions of Li--Liu.  Formalizing them requires
Hardy spaces on vertical strips, contour integration and Mellin inversion
at a level Mathlib does not yet provide.  This directory makes no attempt
to pretend otherwise: it formalizes the elementary layer only.

Also not formalized here: the asymptotic form of Proposition 3.5
(`C = (3/8) phi(N) e^{2s} (1 + O(e^{-s}))`), which needs a lattice-point
estimate rather than a structural fact; and Theorem 5.1, which needs the
spectral theorem for compact self-adjoint operators and a Sturm--Liouville
Green kernel.

## Reproducing

Requires Lean `v4.35.0` (see `lean-toolchain`) and Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.  The `lakefile.toml` points at
a local Mathlib checkout; adjust the `path` in the `require` clause.

    lake build
