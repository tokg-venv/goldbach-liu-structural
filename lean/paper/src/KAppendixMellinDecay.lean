/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixEuler
import KAppendixMellin
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Vertical strip decay and Mellin inversion of the single-scale model -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology FourierTransform
namespace BandCollapse

private def expWeight (σ x : ℝ) : ℂ := (Real.exp (-σ*x) : ℂ)

private theorem smooth_expWeight (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (expWeight σ) := by
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.exp (-σ*x)))

private theorem iteratedDeriv_expWeight (σ : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (expWeight σ) x = (((-σ)^n * Real.exp (-σ*x) : ℝ) : ℂ) := by
  let f := fun y : ℝ => Real.exp (-σ*y)
  have hf : ContDiff ℝ n f := by dsimp [f]; fun_prop
  change iteratedDeriv n (Complex.ofRealCLM ∘ f) x = _
  rw [iteratedDeriv_eq_iteratedFDeriv, Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  change ((iteratedDeriv n f x : ℝ) : ℂ) = _
  rw [show iteratedDeriv n f = _ from iteratedDeriv_exp_const_mul n (-σ)]

private theorem weighted_log_majorant {p : ℝ → ℂ} (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hbound : ∀ n, ∃ C : ℝ, ∀ x, ‖iteratedDeriv n p x‖ ≤ C)
    {T a b : ℝ} (hzero : ∀ x < T, p x = 0) (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ∃ M : ℝ → ℝ, Integrable M ∧ ∀ σ ∈ Set.Icc a b, ∀ x,
      ‖iteratedDeriv n (expWeight σ * p) x‖ ≤ M x := by
  choose C hC using hbound
  have hC₀ (i : ℕ) := (norm_nonneg _).trans (hC i 0)
  let D := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * b^i * C (n-i)
  let e := fun x => Real.exp (-a*x) + Real.exp (-b*x)
  let M := (Set.Ici T).indicator (fun x => D * e x)
  have hb := ha.trans_le hab
  have hi (v : ℝ) (hv : 0 < v) : IntegrableOn (fun x => Real.exp (-v*x)) (Set.Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) T
  refine ⟨M, (integrable_indicator_iff measurableSet_Ici).mpr (((hi a ha).add (hi b hb)).const_mul D), ?_⟩
  intro σ hσ x
  by_cases hx : x < T
  · have he : expWeight σ * p =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [hzero y hy]
    rw [he.iteratedDeriv_eq n]
    simp [M, Set.indicator_of_notMem (show x ∉ Set.Ici T from not_le.mpr hx)]
  · rw [show M x = D*e x from Set.indicator_of_mem (le_of_not_gt hx) _]
    have hz : 0 ≤ σ := ha.le.trans hσ.1
    have he : Real.exp (-σ*x) ≤ e x := by
      by_cases hx' : 0 ≤ x
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσ.1) hx')).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hσ.2) (le_of_not_ge hx'))).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hE : ContDiff ℝ n (expWeight σ) := (smooth_expWeight σ).of_le (by simp)
    have hP : ContDiff ℝ n p := hp.of_le (by simp)
    rw [iteratedDeriv_mul hE.contDiffAt hP.contDiffAt]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [D]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simp only [norm_mul, Complex.norm_natCast, iteratedDeriv_expWeight, Complex.norm_real,
      Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg hz, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (n.choose i : ℝ) * (b^i * e x) * C (n-i) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hz hσ.2 _)
          he (Real.exp_pos _).le (by positivity)) (by positivity)) (hC _ _) (norm_nonneg _) (by
            dsimp [e]; positivity)
      _ = _ := by ring

private theorem log_Fh_data {Ξ α β : ℝ} {f : ℝ → ℂ} (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    let p := fun u => (Fh Ξ α β f (Real.exp (-u)) : ℂ)
    ContDiff ℝ (⊤ : ℕ∞) p ∧ (∀ n, ∃ C : ℝ, ∀ x, ‖iteratedDeriv n p x‖ ≤ C) ∧
      ∀ x < -Real.log (2*Real.exp Ξ), p x = 0 := by
  let q := fun u => (Fh Ξ α β f (Real.exp u) : ℂ)
  have hc : ContDiff ℝ (⊤ : ℕ∞) q := Complex.ofRealCLM.contDiff.comp <|
    (contDiffOn_Fh hΞ hf).comp_contDiff Real.contDiff_exp (fun x => Real.exp_pos x)
  refine ⟨hc.comp contDiff_neg, fun n => ?_, fun x hx => ?_⟩
  · obtain ⟨C, hC⟩ := bounded_iteratedDeriv_log_Fh (α := α) (β := β) hΞ hf n
    refine ⟨C, fun x => ?_⟩
    change ‖iteratedDeriv n (fun u => q (-u)) x‖ ≤ _
    simpa only [iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      (show ‖(-1 : ℝ)^n • iteratedDeriv n q (-x)‖ ≤ C by simpa using hC (-x))
  · have hb : 0 < 2*Real.exp Ξ := by positivity
    change (Fh Ξ α β f (Real.exp (-x)) : ℂ) = 0
    exact_mod_cast Fh_eq_zero_of_exp_le (α := α) (β := β) (hhat := f) hΞ
      ((Real.log_le_iff_le_exp hb).mp (by linarith : Real.log (2*Real.exp Ξ) ≤ -x))

/-- Uniform rapid decay on every closed vertical strip in the right half-plane.
The frequency is normalised as in the Fourier form of Mellin inversion. -/
theorem FhMellin_strip_decay {Ξ α β a b : ℝ} {f : ℝ → ℂ} (hΞ : 0 ≤ Ξ)
    (hf : AppendixProfile Ξ f) (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ∃ C : ℝ, ∀ w : ℂ, w.re ∈ Set.Icc a b →
      (1 + |w.im / (2*Real.pi)|^n) * ‖FhMellin Ξ α β f w‖ ≤ C := by
  let p := fun u => (Fh Ξ α β f (Real.exp (-u)) : ℂ)
  obtain ⟨hp, hb, hz⟩ := log_Fh_data (α := α) (β := β) hΞ hf
  choose M hM hnorm using weighted_log_majorant hp hb hz ha hab
  let G := fun σ => expWeight σ * p
  have hc (k : ℕ) (σ : ℝ) : ContDiff ℝ k (G σ) := ((smooth_expWeight σ).mul hp).of_le (by simp)
  have hi (k : ℕ) {σ : ℝ} (hσ : σ ∈ Set.Icc a b) : Integrable (iteratedDeriv k (G σ)) :=
    (hM k).mono' ((hc k σ).continuous_iteratedDeriv k le_rfl).aestronglyMeasurable
      (ae_of_all _ (hnorm k σ hσ))
  refine ⟨(∫ x, M 0 x) + ((2*Real.pi)^n)⁻¹ * ∫ x, M n x, fun w hw => ?_⟩
  have hFourier := Real.one_add_pow_mul_norm_fourier_le (hc n w.re) (fun k _ => hi k hw) (w.im / (2*Real.pi))
  have hI (k : ℕ) : (∫ x, ‖iteratedDeriv k (G w.re) x‖) ≤ ∫ x, M k x :=
    integral_mono (hi k hw).norm (hM k) (hnorm k w.re hw)
  have he : FhMellin Ξ α β f w = 𝓕 (G w.re) (w.im / (2*Real.pi)) := by
    rw [FhMellin, mellin_eq_fourier]
    rfl
  rw [he]
  exact hFourier.trans (add_le_add (by simpa only [iteratedDeriv_zero] using hI 0)
    (mul_le_mul_of_nonneg_left (hI n) (by positivity)))

/-- The transform is absolutely integrable on each positive vertical line. -/
theorem verticalIntegrable_FhMellin {Ξ α β σ : ℝ} {f : ℝ → ℂ} (hΞ : 0 ≤ Ξ)
    (hf : AppendixProfile Ξ f) (hσ : 0 < σ) : Complex.VerticalIntegrable (FhMellin Ξ α β f) σ := by
  obtain ⟨C, hC⟩ := FhMellin_strip_decay (α := α) (β := β) hΞ hf hσ le_rfl 2
  have hm : Continuous (fun t : ℝ => FhMellin Ξ α β f (σ+t*Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (differentiableAt_FhMellin (α := α) (β := β) hΞ hf (w := (σ:ℂ)+t*Complex.I) (by simpa using hσ)).continuousAt.comp (f := fun x : ℝ => (σ:ℂ)+x*Complex.I) (by fun_prop)
  have hπ : 2*Real.pi ≠ 0 := by positivity
  have hmaj : Integrable (fun t : ℝ => (1+(t/(2*Real.pi))^2)⁻¹) := by
    simpa only [div_eq_inv_mul] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hπ)
  apply (hmaj.const_mul C).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro t
  obtain H := hC ((σ:ℂ)+t*Complex.I) (by simp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, sq_abs] at H
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact H

/-- Mellin inversion at every positive scale, with all integrability inputs discharged. -/
theorem mellinInv_FhMellin {Ξ α β σ x : ℝ} {f : ℝ → ℂ} (hΞ : 0 ≤ Ξ)
    (hf : AppendixProfile Ξ f) (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ (FhMellin Ξ α β f) x = (Fh Ξ α β f x : ℂ) := by
  apply mellinInv_mellin_eq σ _ hx (mellinConvergent_Fh hΞ hf (by simpa using hσ))
    (verticalIntegrable_FhMellin hΞ hf hσ)
  exact Complex.continuous_ofReal.continuousAt.comp ((continuousOn_Fh hΞ hf).continuousAt (Ici_mem_nhds hx))

end BandCollapse
