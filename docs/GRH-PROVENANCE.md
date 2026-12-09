# Provenance of the Dirichlet GRH input

The project does not assume GRH as an axiom.  It vendors a Lean 4 proof of RH
and of GRH for all Dirichlet L-functions and re-exports its five main
theorems in `lean/paper/src/GRHAvailable.lean`.

## Source

- Upstream: `https://github.com/lsernau/grh-lean.git`
- Local checkout: `lean/grh-lean` (ignored by the paper repository via
  `lean/.gitignore`, so it is not a submodule and is not committed)
- Local commit: `72fead102f663d5c7a407964a13dc0cf9d977207`
  (2026-11-25, "Lean proof of GRH")
- Proof lineage: Levent Alpöge, with Claude; compact edition about 76k lines,
  readable edition about 300k lines.

## What the paper library imports

`GRHAvailable.lean` imports `Main` and re-exports:

- `riemannHypothesis : RiemannHypothesis`
- `riemannZeta_eq_zero_re`
- `LFunction_ne_zero_of_half_lt_re`
- `LFunction_eq_zero_re`
- `LFunction_eq_zero_re_of_isPrimitive`

The paper's operator files use
`GoldbachSpectral435.Unconditional.local_GRH N`, which is the uniform-in-N
form supplied by this import.

## Local check performed

```sh
cd lean/grh-lean/grh-compact
lake env lean scripts/PrintAxioms.lean
```

Output (2026-12-09, Lean 4.35.0):

```text
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The `Challenge.lean` file contains the same statements with `sorry`; it is a
Comparator input and is not imported by `Main`.

## Caveat

This is an external research artifact, not a proof produced by this project.
The local axiom check is strong evidence that Lean's kernel accepts the five
statements under the three standard axioms, but a full independent rebuild
requires Lean 4.35.0, the pinned Mathlib, and a large-memory machine.  The
paper-level notes may still use GRH as a black-box theorem; the import makes
that black box a theorem rather than a hypothesis.
