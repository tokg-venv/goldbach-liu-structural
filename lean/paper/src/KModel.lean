/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KBlock
import H0Seven12SN
import Operator

/-!
# The model term `K_N` and the `K` block's quadratic form

`Operator.lean` keeps the model term as a free parameter `K : ℂ → ℂ → ℂ`, because
Theorem 3.1 is stated for an arbitrary model.  The paper does define it:

  (2.11)  `K_N(s,z) = N^{-s-z} S_N(s+z) K_-(s,z)`,

with `S_N` the density series (2.10) and `K_-` the signed Beta sum of (2.9).
`Kminus` and the algebraic identity behind it — Lemma 4.1,
`KBlock.signed_sum_eq_Kminus`, which is proved from the three Beta identities —
are already in the repository; what was missing is the composition `K_N` itself.

This file fills that in, so that `Operator.KNVanishes` becomes a statement about
a concrete functional `KquadForm` rather than about an arbitrary `quadK`.

## What remains

Theorem 3.2 — that `KquadForm` annihilates band-limited contour elements under
`e^Ξ < N²/2` — is *not* proved here.  Its inputs are (i) Lemma 4.1, which is
proved (`signed_sum_eq_Kminus`), and (ii) the contour shift of the model, which
is the paper's Proposition 4.4/4.5 plus the three Beta identities evaluated on
the shifted contour.  Until (ii) is formalized, `KNVanishes` stays a hypothesis
of `T_quadForm_vanishes`; the difference is that it is now a hypothesis about a
named object.
-/

set_option autoImplicit false

noncomputable section

namespace BandCollapse

/-- **The model term `K_N` of (2.11).**

**Exactness warning.** `SN` is the density series `∑_k 𝔖(kN) k^{-w}`, which is *not*
summable for `Re w ≤ 1` (`singularSeries (kN) ≥ 2 C₂ > 0`).  Lean's `tsum` is then `0`, so on
the contour (`Re(s + conj z) ≤ 1/4`) this definition degenerates to `0`.  This is a vacuously
zero definition there, not the analytic continuation of Li--Liu's model term; see
`KModelVacuity.SN_eq_zero_of_re_le_one` and `docs/LEMMA34-STATUS.md` §D.14. -/
noncomputable def KN (N : ℕ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * SN N (s + z) * Kminus s z

/-- `K_N` is symmetric in the two contour variables, because `K_-` is
(`Kminus_comm`) and `s + z` is symmetric. -/
theorem KN_comm (N : ℕ) (s z : ℂ) : KN N s z = KN N z s := by
  unfold KN
  rw [show s + z = z + s from by ring, Kminus_comm]

/-- **Naming warning.** This is `TquadForm` at model term `KN`, i.e. the quadratic form of the
whole `T_N = P_N - D_N - K_N`, not of the `K` block alone (see `ContourKernelBlocks.hadd_holds`).
The actual K-block functional is `ContourKernelBlocks.KquadFormBlock`.  Historically this
definition was mislabelled; it is retained only for the restatement `KquadForm_vanishes_iff`. -/
noncomputable def KquadForm (N : ℕ) [NeZero N] (α β : ℝ) (h : ContourFun) : ℂ :=
  TquadForm N (fun s z => KN N s z) α β h

/-- `KNVanishes` for the concrete functional is exactly the assertion that the
`K` block contributes nothing.  This is a restatement, not a proof: it records
that the hypothesis of `T_quadForm_vanishes` is now about a defined object. -/
theorem KquadForm_vanishes_iff {N : ℕ} [NeZero N] (α β : ℝ) :
    KNVanishes (KquadForm N α β) ↔ ∀ h : ContourFun, KquadForm N α β h = 0 :=
  Iff.rfl

end BandCollapse