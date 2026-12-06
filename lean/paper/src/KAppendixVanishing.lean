/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixClosed
import ContourFinal

/-! # The half-bandwidth vanishing threshold for the continued K block -/

set_option autoImplicit false
noncomputable section
namespace BandCollapse

/-- The signed continued K block uses the negative of the paper's unsigned closed form. -/
theorem KquadFormBlockC_closed_form {N : ℕ} [NeZero N] {α β Ξ : ℝ} {Ψ : ℝ → ℂ}
    {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) :
    KquadFormBlockC N α β h = -∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) *
      (Fh Ξ α β (appendixProfileOfDensity Ψ) (((k+1)*N : ℕ) : ℝ) : ℂ) := by
  simp only [KquadFormBlockC, KkernelC, neg_div, TquadFormKernel_neg,
    KNc_quadForm_closed_form B hα hβ hα' hβ' hab]

/-- Theorem 3.2 for the analytically continued K block, including the threshold
itself. It holds for every smooth band-limited Fourier density on two distinct lines. -/
theorem KquadFormBlockC_vanishes_at_half {N : ℕ} [NeZero N] {α β Ξ : ℝ} {Ψ : ℝ → ℂ}
    {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hband : Real.exp Ξ ≤ (N : ℝ)/2) : KquadFormBlockC N α β h = 0 := by
  have he (k : ℕ) : Fh Ξ α β (appendixProfileOfDensity Ψ) (((k+1)*N : ℕ) : ℝ) = 0 := by
    apply Fh_eq_zero_of_exp_le B.nonnegXi
    have hn : N ≤ (k+1)*N := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hnr : (N : ℝ) ≤ (((k+1)*N : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  simp only [KquadFormBlockC_closed_form B hα hβ hα' hβ' hab, he, Complex.ofReal_zero,
    mul_zero, tsum_zero, neg_zero]

/-- The continued residual quadratic form vanishes on the band after the K-block
integrability and vanishing theorems have both been applied. -/
theorem T_Nc_quadForm_vanishes_of_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hM : 2*M < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hαc : α ≤ c) (hβc : β ≤ c) (hc : 1/2 < c) (hCI : 0 ≤ C_I)
    (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4) (hK : 0 ≤ K)
    (hhol : ∀ χ : DirichletCharacter ℂ N, DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_I * Real.log ((N : ℝ) * (|t|+2)) * (1+Real.log (|t|+2))) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h → TquadForm N (KNc N) α β h = 0 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  apply T_Nc_quadForm_vanishes_on_band hN hN hM hα hβ hα' hβ' hαc hβc hc hCI hC2 hC4 hK hhol hgrowth
  intro h B
  apply KquadFormBlockC_vanishes_at_half (appendixBand_of_bandContour B) hα hβ hα' hβ' hab
  have hMN : 2*(M:ℝ) < N := by exact_mod_cast hM
  linarith [B.expM]

end BandCollapse
