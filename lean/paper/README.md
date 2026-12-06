# Lean formalization of the paper

Lean 4 + Mathlib formalization accompanying
*Band-limited collapse and structural bounds for the residual operator
in a conditional proof of Goldbach*.


## Build dependencies

After cloning, initialize the pinned number-theory sources from the repository root:

```sh
git submodule update --init --depth 1 lean/paper/vendor/goldbach-compat/upstream
python3 lean/paper/vendor/goldbach-compat/verify_source.py
```

Keep the independent `grh-lean` checkout in `lean/grh-lean/` at `72fead102f663d5c7a407964a13dc0cf9d977207`. After preparing grh and grh-compact, run `lake build` in `lean/paper/` and `python3 audit_all.py` in `lean/`. The compatibility package follows the spectral project's published renaming of Wiener's finite-difference function, whose original name is also used by grh-compact. [Source verification](vendor/goldbach-compat/README.md)

## Current scale and what is checked

- The full build uses `lake build`. The project audit prints its declaration count and checks each reported axiom against the allowed set.
- Every committed module is `sorry`-free and uses only Lean's kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Each green step is committed through `lean/commit.sh` (build + audit + push).

## What is formalized

### 1. The elementary layer (no analytic input)

Support ranges and finiteness of the shift range (Section 6, Remark 6.2):
`Separated`, `plus_class_vanishes`, `minus_class_vanishes`, `plus_class_pos`,
`shifts_bdd_above`, `J_integrand_eq_zero`, `J_eq_zero`.

The threshold Theta (Section 9.7): `eta_mul_one_sub_le`, `Theta`, `Theta_ge_one`,
`Theta_half`; the variational step (Section 5): `norm_ge_bilinear`; counting in the
linear regime (Section 3.1, Proposition 3.5): `plus_class_empty_of_lt`,
`minus_class_eq`, `no_admissible_pair_of_two_mul_le`.

### 2. Lemma 7.2 chain (Li--Liu (7.5)/(7.6))

The diagonal double-contour identity `H0Seven12Diag.seven5_double_contour_eq` and
the remaining parts of Lemma 7.2 are complete; see `docs/REMAINING.md` and
`lean/HANDOFF.md` for the module list.

### 3. Lemma 3.4 chain (Li--Liu Section 3) -- complete

GRH is available as a theorem (`src/GRHAvailable.lean`, re-exporting the
`grh-compact` package: `grh_dirichletL_zeros`, `grh_dirichletL_nonvanishing`,
`grh_primitive_dirichletL_zeros`).  On top of it, 21 modules formalize Lemma 3.4:

| Result | Module / theorem |
|---|---|
| (3.5) zero enumeration and counting | `Lemma34Hyp`, `Lemma34ZeroCount` (`zeroCountUpTo_le`) |
| (3.6) `Lambda'/Lambda(1/2+s) - Lambda'/Lambda(2) = Z_chi(s)` | `Lemma34Zchi` (`Zchi_eq_logDeriv`) |
| (3.8) explicit identity for `g_chi` | `Lemma34Identity` (`gchi_eq_lemma34`) |
| (3.9) `log N . (1+log)` growth bound | `Lemma34ZeroGrowth` (`gchi_growth`, **no residual hypothesis**) |

The (3.9) proof goes through the chain `Lemma34ZeroTerm` -> `Lemma34StripSum` ->
`Lemma34LocalCount` -> `Lemma34Shell` -> `Lemma34ShellSum` -> `Lemma34NearSum` ->
`Lemma34Geom` -> `Lemma34GeomWeighted` -> `Lemma34FarSum` -> `Lemma34Region` ->
`Lemma34ZeroGrowth` (three-region split of the zero series plus
`summable_of_sum_le` and `Real.tsum_le_of_sum_le`).

Remaining assumptions (the paper's cited standard results, not introduced by this
formalization):

1. `Lemma33Data` -- the Mittag-Leffler expansion (3.4) of the completed primitive
   L-function and the complex Stirling estimate (paper cites [7]);
2. `heuler` -- the Euler-factor relation
   `(L'/L)(u,chi) = (L*'/L*)(u) + e_chi(u)` for `Re u > 1/2`.

Both are recorded, with exact preconditions and the missing Mathlib infrastructure,
in `docs/LEMMA34-STATUS.md`.

## What is *not* formalized, and why

- The contour shift of Theorems 3.1/3.2 is only partially formalized (as of
  Round 158).  On the band-limited class the P-block contour evaluation is proved
  (`ContourPBlock.PquadForm_eq_quadForm`) and the class-restricted assembly exists
  (`ContourAssembly.PNQuadFormIdentity_on_band`, `PN_collapse_on_band`,
  `hD_on_band`); the D-block hypothesis `hD` is now a theorem
  (`ContourDMirror.hD_of_band`), and the algebraic part of `hadd` is proved
  (`ContourKernelBlocks.hadd_holds`).  Still open: the Proposition 5.3-type
  integrability `KernelIntegrable` for the three blocks, the P-block Fubini
  identification `TquadFormKernel Pkernel = PquadForm`, the K-block vanishing
  (Theorem 3.2, `KNVanishes`), and the final unconditional assembly of Theorems
  3.1/3.2.  The precise prerequisites are recorded in
  `docs/LEMMA34-STATUS.md` section D.
- The Hexagon matrix-element identity (Theorem 6.1) and the band-limited collapse
  beyond the conditional reductions already formalized (Theorems 3.1/3.2).
- Proposition 7.4 (Hardy spaces on vertical strips) and the unconditional form of the
  main theorem.
- The asymptotic form of Proposition 3.5
  (`C = (3/8) phi(N) e^{2s} (1 + O(e^{-s}))`), which needs a lattice-point estimate;
  and Theorem 5.1, which needs the spectral theorem for compact self-adjoint operators
  and a Sturm--Liouville Green kernel.

## Reproducing

Requires the Lean toolchain pinned in `lean-toolchain` and Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` (the `lakefile.toml` points at a local
Mathlib checkout; adjust the `path` in the `require` clause).

    cd lean/paper && lake build
    cd lean && python3 audit_all.py
