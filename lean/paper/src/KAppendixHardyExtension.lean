/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixProfileSpace
import KAppendixBandMap

/-! # The closed form and vanishing theorem on band-limited H² traces -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The signed closed form for every square-integrable angular Fourier
density supported almost everywhere in the band. Both contour traces come
from the same density; the representative may be arbitrary on a null set. -/
theorem KquadFormBlockC_closed_form_L2 {N : ℕ} [NeZero N] {Ξ α β : ℝ} {φ : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hφ : MemLp φ 2) (hs : ∀ᵐ x ∂volume, Ξ < |x| → φ x = 0)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) :
    KquadFormBlockC N α β (appendixContour α β φ) =
      -∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) * (Fh Ξ α β φ (((k+1)*N : ℕ) : ℝ) : ℂ) := by
  let U := Lp ℂ 2 (volume : Measure ℝ)
  let V := fun f : U => (bandLineL2 Ξ α f, bandLineL2 Ξ β f)
  let S := fun g : ℝ → ℂ => ∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) * (Fh Ξ α β g (((k+1)*N : ℕ) : ℝ) : ℂ)
  obtain ⟨Q,hQ,hrep⟩ := exists_continuous_KquadFormBlockC_L2 (N := N) hα hβ hα' hβ'
  have hval {f : U} {g : ℝ → ℂ} (he : ⇑f =ᵐ[volume] g) (hg : ∀ᵐ x ∂volume, Ξ < |x| → g x = 0) :
      Q (V f) = KquadFormBlockC N α β (appendixContour α β g) :=
    hrep _ _ (bandLineL2_ae f he hg) (bandLineL2_ae f he hg)
  have hS {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) : S f = S g := by
    apply tsum_congr
    intro k
    rw [Fh_congr_ae (by positivity) he]
  have hclos : IsClosed {f : U | Q (V f) = - S f} := by
    apply isClosed_eq (hQ.comp ((bandLineL2 Ξ α).continuous.prodMk (bandLineL2 Ξ β).continuous))
    apply Continuous.neg
    simpa only [S,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using continuous_K_closed_series_L2 (N := N) hΞ α β
  have hd : closure {f : U | ∃ g : ℝ → ℂ, AppendixProfile Ξ g ∧ f =ᵐ[volume] g} ⊆
      {f : U | Q (V f) = - S f} := by
    apply closure_minimal _ hclos
    rintro f ⟨g,hg,he⟩
    change Q (V f) = - S f
    rw [hval he (ae_of_all _ hg.support), hS he,
      KquadFormBlockC_closed_form (appendixBand_of_angularProfile hΞ hg α β) hα hβ hα' hβ' hab,
      appendixProfileOfDensity_appendixDensity]
  have hf : ∀ᵐ x ∂volume, Ξ < |x| → hφ.toLp φ x = 0 := by
    filter_upwards [hφ.coeFn_toLp,hs] with x hx hx' using fun h => hx.trans (hx' h)
  have hend : Q (V (hφ.toLp φ)) = - S (hφ.toLp φ) := hd (mem_closure_smoothProfiles _ hf)
  rwa [hval hφ.coeFn_toLp hs,hS hφ.coeFn_toLp] at hend

/-- The half-bandwidth vanishing theorem on the paper's band-limited H²
trace class, including equality at the edge. -/
theorem KquadFormBlockC_vanishes_at_half_L2 {N : ℕ} [NeZero N] {Ξ α β : ℝ} {φ : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hφ : MemLp φ 2) (hs : ∀ᵐ x ∂volume, Ξ < |x| → φ x = 0)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hband : Real.exp Ξ ≤ (N:ℝ)/2) :
    KquadFormBlockC N α β (appendixContour α β φ) = 0 := by
  rw [KquadFormBlockC_closed_form_L2 hΞ hφ hs hα hβ hα' hβ' hab]
  have he (k : ℕ) : Fh Ξ α β φ (((k+1)*N : ℕ):ℝ) = 0 := by
    apply Fh_eq_zero_of_exp_le hΞ
    have hnat : N ≤ (k+1)*N := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    have hh : (N:ℝ) ≤ (((k+1)*N : ℕ):ℝ) := by exact_mod_cast hnat
    linarith
  simp only [he,Complex.ofReal_zero,mul_zero,tsum_zero,neg_zero]

end BandCollapse
