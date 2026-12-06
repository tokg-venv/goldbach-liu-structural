/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixMellinDecay
import KAppendixSeries

/-! # Mellin representation of the regularised K quadratic form (Lemma B) -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace BandCollapse

private theorem norm_dyadic_ratio {ρ : ℝ} (hρ : 0 ≤ ρ) (w : ℂ) :
    ‖(ρ : ℂ) * (2 : ℂ)^(w-1)‖ = ρ * (2 : ℝ)^(w.re-1) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.sub_re, Complex.one_re]

/-- At a line of absolute convergence, inversion of each scale commutes with
the absolutely summable dyadic-Dirichlet expansion. -/
private theorem etaScale_series_eq_mellin_of_dirichlet {N : ℕ} {Ξ α β ρ σ ε : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (hσ : 0 < σ)
    (hdir : ∀ w : ℂ, w.re = σ →
      Summable (fun l : ℕ => ‖cCoeffAbel ε N l * (l : ℂ)^(-w)‖) ∧
      etaEps ε w * PNprod N w = ∑' l : ℕ, cCoeffAbel ε N l * (l : ℂ)^(-w))
    (hρ : 0 ≤ ρ) (hq : ρ * (2 : ℝ)^(σ-1) < 1) :
    (∑' j, (etaScaleWeight ρ j : ℂ) * etaScaleInner N ε Ξ α β f j) =
      (1/(2*Real.pi) : ℝ) • ∫ t, FhMellin Ξ α β f (onLine σ t) * (N : ℂ)^(-onLine σ t) *
        etaScaleDensityFactor N ε ρ (onLine σ t) := by
  let W := onLine σ
  let φ := fun t => FhMellin Ξ α β f (W t)
  let J := fun t => ((1/(2*Real.pi) : ℝ) : ℂ) * φ t
  have hφ : Integrable φ := verticalIntegrable_FhMellin hΞ hf hσ
  have hJ : Integrable J := hφ.const_mul _
  let D := etaScaleDensityTerm N ε ρ
  let a := fun p : ℕ × ℕ => ‖D (σ : ℂ) p‖
  let F := fun p t => D (W t) p * J t
  have hW (t : ℝ) : (W t).re = σ := by simp [W, onLine]
  have hr {w : ℂ} (hw : w.re = σ) : ‖(ρ : ℂ)*(2 : ℂ)^(w-1)‖ < 1 := by rwa [norm_dyadic_ratio hρ, hw]
  have ha : Summable a := summable_norm_etaScaleDensityTerm_of_dirichlet N (hr rfl)
    (hdir _ rfl).1
  have hn (p : ℕ × ℕ) (t : ℝ) : ‖F p t‖ = a p * ‖J t‖ := by
    simp only [F, a, D, etaScaleDensityTerm, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (etaScale_pos hN _ _), Complex.neg_re, Complex.ofReal_re, hW]
  have hm (p : ℕ × ℕ) : Continuous (fun t => D (W t) p) := by
    simp only [D, etaScaleDensityTerm, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (etaScale_pos hN p.1 p.2).ne'), W, onLine]
    fun_prop
  have hi (p : ℕ × ℕ) : Integrable (F p) := (hJ.norm.const_mul (a p)).mono'
    ((hm p).aestronglyMeasurable.mul hJ.aestronglyMeasurable) (ae_of_all _ fun t => (hn p t).le)
  have hs : Summable (fun p => ∫ t, ‖F p t‖) := by
    simp only [hn, integral_const_mul]
    exact ha.mul_right _
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  let c := fun p : ℕ × ℕ => (etaScaleWeight ρ p.1 : ℂ) * cCoeffAbel ε N (p.2+1)
  let v := fun p : ℕ × ℕ => c p * (Fh Ξ α β f (etaScale N p.1 p.2) : ℂ)
  have hinv (p : ℕ × ℕ) : ∫ t, F p t = v p := by
    have he (t) : F p t = c p * (((1/(2*Real.pi) : ℝ) : ℂ) * ((etaScale N p.1 p.2 : ℂ)^(-W t) * φ t)) := by
      unfold F c D etaScaleDensityTerm J
      ring
    simp only [he, integral_const_mul]
    exact congrArg (c p * ·) (mellinInv_FhMellin hΞ hf hσ (etaScale_pos hN p.1 p.2))
  have hv : Summable (fun p => ‖v p‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => (hinv p) ▸ norm_integral_le_integral_norm (F p))
  have he (t : ℝ) : (∑' p, F p t) =
      ((1/(2*Real.pi) : ℝ) : ℂ) * (φ t * (N : ℂ)^(-W t) * etaScaleDensityFactor N ε ρ (W t)) := by
    obtain ⟨hcs, hdir⟩ := hdir _ (hW t)
    simp only [F, tsum_mul_right, D, ← etaScaleDensityFactor_eq_tsum_of_dirichlet N (hr (hW t)) hcs hdir, J]
    ring
  rw [funext hinv] at hsum
  calc
    _ = ∑' p : ℕ × ℕ, v p := by
      rw [hv.of_norm.tsum_prod]
      simp only [v, c, mul_assoc, tsum_mul_left, etaScaleInner]
    _ = _ := by
      rw [hsum.tsum_eq]
      simp only [he, integral_const_mul, Complex.real_smul, φ, W]

/-- Termwise Mellin inversion on a line to the right of one. -/
theorem etaScale_series_eq_mellin {N : ℕ} {Ξ α β ρ σ : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (hσ : 1 < σ)
    (hρ : 0 ≤ ρ) (hq : ρ * (2 : ℝ)^(σ-1) < 1) :
    (∑' j, (etaScaleWeight ρ j : ℂ) * etaScaleInner N 0 Ξ α β f j) =
      (1/(2*Real.pi) : ℝ) • ∫ t, FhMellin Ξ α β f (onLine σ t) * (N : ℂ)^(-onLine σ t) *
        etaScaleDensityFactor N 0 ρ (onLine σ t) :=
  etaScale_series_eq_mellin_of_dirichlet hN hΞ hf (zero_lt_one.trans hσ)
    (fun w hw => cCoeffAbel_zero_dirichlet (by rwa [hw]) N) hρ hq

/-- Positive Abel damping also permits Mellin lines in the open critical strip. -/
theorem etaScale_damped_series_eq_mellin {N : ℕ} {Ξ α β ρ σ ε : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (hε : 0 < ε) (hσ : 0 < σ)
    (hρ : 0 ≤ ρ) (hq : ρ * (2 : ℝ)^(σ-1) < 1) :
    (∑' j, (etaScaleWeight ρ j : ℂ) * etaScaleInner N ε Ξ α β f j) =
      (1/(2*Real.pi) : ℝ) • ∫ t, FhMellin Ξ α β f (onLine σ t) * (N : ℂ)^(-onLine σ t) *
        etaScaleDensityFactor N ε ρ (onLine σ t) :=
  etaScale_series_eq_mellin_of_dirichlet hN hΞ hf hσ
    (fun w hw => ⟨summable_norm_cCoeffAbel N hε (by rwa [hw]),
      etaEps_mul_PNprod_eq_tsum_cCoeffAbel N hε (by rwa [hw])⟩) hρ hq

/-- Appendix K, Lemma B. The dyadically regularised contour quadratic form is a
single Mellin integral on every line in the paper's open range. -/
theorem etaScaleKernel_quadForm_mellin {N : ℕ} [NeZero N] {α β Ξ ρ σ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hσ : 1 < σ) (hσ' : σ < 1 + Real.logb 2 (1/ρ)) :
    TquadFormKernel (fun s z => etaScaleKernel N 0 ρ s (starRingEnd ℂ z) /
      ((1+s)*(1+starRingEnd ℂ z))) α β h =
      (1/(2*Real.pi) : ℝ) • ∫ t, FhMellin Ξ α β (appendixProfileOfDensity Ψ) (onLine σ t) *
        (N : ℂ)^(-onLine σ t) * etaScaleDensity N 0 ρ (onLine σ t) := by
  have hq' := (Real.lt_logb_iff_rpow_lt (by norm_num : 1 < (2 : ℝ)) (by positivity : 0 < 1/ρ)).mp
    (show σ-1 < Real.logb 2 (1/ρ) by linarith)
  have hq : ρ*(2 : ℝ)^(σ-1) < 1 := by simpa only [mul_comm ρ] using (lt_div_iff₀ hρ).mp hq'
  rw [etaScaleKernel_quadForm_zero_abel B hα hβ hα' hβ' hab hρ.le hρ'.le,
    etaScale_series_eq_mellin (Nat.pos_of_ne_zero (NeZero.ne N)) B.nonnegXi (appendixProfile_of_appendixBand B)
      hσ hρ.le hq]
  simp only [etaScaleDensity, show ∀ a b c d : ℂ, a*b*(c*d) = c*(a*b*d) by intros; ring,
    integral_const_mul, Complex.real_smul]
  ring

end BandCollapse
