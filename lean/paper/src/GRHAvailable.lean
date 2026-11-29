import Main

/-!
# GRH, imported and not assumed

Li--Liu's theorem takes `GRH(N)` as a hypothesis.  The formalisation in
`lean/grh-lean/grh-compact` proves it, axiom-cleanly: `lake env lean
scripts/PrintAxioms.lean` there reports only `propext`, `Classical.choice` and
`Quot.sound` for each of the five mains theorems.  This module re-exports those
theorems into the paper library, so that from here on GRH is a *theorem* and not a
hypothesis.

The statements re-exported are, verbatim from `grh-compact/src/Statements.lean`:

* `RiemannHypothesis`: every zero of `riemannZeta` that is not `-2(n+1)` and not `1`
  has real part `1/2`;
* `DirichletLZerosOnLine`: for every `N`, every character `chi mod N` and every `s` with
  `0 < re s < 1`, `L(chi,s) = 0` forces `re s = 1/2`;
* `DirichletLNonvanishingRightOfHalf`: for every `N`, `chi` and `s` with `1/2 < re s`
  and `s != 1` (or `chi != 1`), `L(chi,s) != 0`;
* the primitive-character version of the second.

This is the uniform-in-`N` form, which is what `GRH(N)` means in the paper.
-/

/-- The Riemann hypothesis, as a theorem. -/
theorem grh_riemannHypothesis : RiemannHypothesis := riemannHypothesis

/-- Every nontrivial zero of `riemannZeta` has real part `1/2`. -/
theorem grh_riemannZeta_zeros : RiemannZetaZerosOnLine := riemannZeta_eq_zero_re

/-- GRH for Dirichlet `L`-functions, zeros form. -/
theorem grh_dirichletL_zeros : DirichletLZerosOnLine := LFunction_eq_zero_re

/-- GRH for Dirichlet `L`-functions, nonvanishing form. -/
theorem grh_dirichletL_nonvanishing : DirichletLNonvanishingRightOfHalf :=
  LFunction_ne_zero_of_half_lt_re

/-- GRH for primitive characters. -/
theorem grh_primitive_dirichletL_zeros : PrimitiveDirichletLZerosOnLine :=
  LFunction_eq_zero_re_of_isPrimitive
