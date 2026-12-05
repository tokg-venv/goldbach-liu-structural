/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourKernelBlocks
import Hexagon

set_option autoImplicit false

/-!
# The closed-form interface for the corrected K-block theorem

The paper's Appendix app:K proves the exact closed form

  <K_N h,h> = sum_{k>=1} Sfrak(kN) F_h(kN)

for every band-limited contour element h, where F_h is the sesquilinear
single-scale model of the appendix.  Its support property
supp F_h subset [0, 2 e^Xi] then gives Theorem 3.2 (vanishing under e^Xi <= N/2),
because kN >= N > 2 e^Xi for every k >= 1.

This file records the logical part of that argument in Lean, independent of
the analytic construction of F_h:

* KAppendixData bundles an abstract F : R -> C with the two properties used
  downstream (support and closed form);
* KquadFormBlock_eq_zero_of_appendix proves that such data forces the K-block
  quadratic form to vanish on the band-limited class;
* KquadFormBlock_zero_on_band_of_appendix packages the result in the exact
  shape expected by ContourFinal.T_N_quadForm_vanishes_on_band.

What is not done here: constructing F_h from the paper's contour integrals
and proving the closed form.  That is the analytic content of the appendix
(eta-scale identity, Mellin inversion, contour shift, sharpness, H^2
extension) and is the remaining formalisation target.  This file makes that
target a precise Lean statement rather than the old opaque hypothesis hKvan.
-/

noncomputable section

open scoped BigOperators

namespace BandCollapse

/-- The two properties of the paper's F_h that are used to deduce Theorem 3.2. -/
structure KAppendixData (N : ℕ) (α β : ℝ) (Ξ : ℝ) : Type where
  /-- The sesquilinear single-scale model F_h of Appendix app:K. -/
  F : ℝ → ℂ
  /-- F_h is supported in [0, 2 e^Xi] (Appendix app:K, Proposition 1). -/
  support : ∀ A : ℝ, F A ≠ 0 → 0 ≤ A ∧ A ≤ 2 * Real.exp Ξ
  /-- The exact closed form of Appendix app:K, Theorem 1. -/
  closed_form : ∀ h : ContourFun,
    KquadFormBlock N α β h
      = ∑' k : ℕ,
          (singularSeries ((k + 1) * N) : ℂ) * F ((((k + 1) * N : ℕ) : ℝ))

/-- The abstract closed-form statement, for use as an explicit hypothesis. -/
def KClosedFormIdentity (N : ℕ) (α β Ξ : ℝ) : Prop :=
  ∃ F : ℝ → ℂ,
    (∀ A : ℝ, F A ≠ 0 → 0 ≤ A ∧ A ≤ 2 * Real.exp Ξ) ∧
    (∀ h : ContourFun,
      KquadFormBlock N α β h
        = ∑' k : ℕ,
            (singularSeries ((k + 1) * N) : ℂ) * F ((((k + 1) * N : ℕ) : ℝ)))

/-- A closed-form identity gives the bundle used by the vanishing argument. -/
noncomputable def KClosedFormIdentity.toData {N : ℕ} {α β Ξ : ℝ}
    (h : KClosedFormIdentity N α β Ξ) : KAppendixData N α β Ξ :=
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- **From the closed form to K-block vanishing.**  If 2M < N and
e^Xi <= M, then every scale kN (k >= 1) lies beyond the support [0, 2 e^Xi]
of F_h, so the closed-form series is identically zero. -/
theorem KquadFormBlock_eq_zero_of_appendix
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (D : KAppendixData N α β Ξ)
    (h : ContourFun) (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
    KquadFormBlock N α β h = 0 := by
  rw [D.closed_form h]
  have hterm : ∀ k : ℕ,
      (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ)) = 0 := by
    intro k
    by_contra hne
    have hFne : D.F ((((k + 1) * N : ℕ) : ℝ)) ≠ 0 := by
      intro hF0
      exact hne (by rw [hF0, mul_zero])
    have hsupp := D.support _ hFne
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hge : (N : ℝ) ≤ (((k + 1) * N : ℕ) : ℝ) := by
      have hnat : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos k)
      exact_mod_cast hnat
    have h2M : (2 : ℝ) * (M : ℝ) < (N : ℝ) := by exact_mod_cast hM
    have hexp : (2 : ℝ) * Real.exp Ξ ≤ 2 * (M : ℝ) := by
      nlinarith [B.expM]
    have hgt : (2 : ℝ) * Real.exp Ξ < (((k + 1) * N : ℕ) : ℝ) := by
      linarith
    linarith [hsupp.2]
  have hsum : (∑' k : ℕ,
      (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ))) = 0 := by
    rw [show (∑' k : ℕ,
        (singularSeries ((k + 1) * N) : ℂ) * D.F ((((k + 1) * N : ℕ) : ℝ)))
        = ∑' k : ℕ, (0 : ℂ) from tsum_congr hterm]
    exact tsum_zero
  exact hsum

/-- **The K-block vanishes on the band-limited class**, packaged in the exact
shape of the hKvan hypothesis of ContourFinal. -/
theorem KquadFormBlock_zero_on_band_of_appendix
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (D : KAppendixData N α β Ξ) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlock N α β h = 0 :=
  fun h B => KquadFormBlock_eq_zero_of_appendix hN0 hM D h B

/-- **hKvan from a closed-form identity.** -/
theorem KquadFormBlock_zero_on_band_of_closedForm
    {N M : ℕ} [NeZero N] {α β c C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN0 : 0 < N) (hM : 2 * M < N)
    (hclosed : KClosedFormIdentity N α β Ξ) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlock N α β h = 0 :=
  KquadFormBlock_zero_on_band_of_appendix hN0 hM hclosed.toData

end BandCollapse
