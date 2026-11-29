import MellinPow10
import BetaBound

namespace BandCollapse

open MeasureTheory

/-- **The `(r,t)` kernel of the second exchange** (named, so that the codomain type is fixed). -/
noncomputable def outerKernel (Φ : ℝ → ℂ) (σ : ℝ) (w : ℂ) (p : ℝ × ℝ) : ℂ :=
  (((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1
    * (mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)
      * (((p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)))
        * Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) w))

/-- **Joint integrability of the second exchange.**  The modulus is dominated by
`(C/(1+t^2)) * L * 1_[1/3,2/3](r)`: the Mellin factor decays quadratically, `phi` is bounded
(norm_phi_le, using the support of `Phi`), and the Beta factor is bounded by norm_Beta_le. -/
theorem outer_integrand_joint_integrable {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hFmeas : AEStronglyMeasurable (outerKernel Φ σ w)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) :
    Integrable (outerKernel Φ σ w)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨C, hC⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := σ) hσ hM₂ hsupp₂ hsupp
    hsupp' hdiff hcd hdiff' hcd'
  have hCnn : (0 : ℝ) ≤ C := by
    have h0 := hC 0
    have h' : ‖mellin Φ ((σ : ℂ) + (0 : ℝ) * Complex.I)‖ ≤ C := by simpa using h0
    exact le_trans (norm_nonneg _) h'
  set B₀ : ℝ := ∫ x in (0 : ℝ)..1, x ^ ((1 / 2 - σ) - 1) * (1 - x) ^ (w.re - 1) with hB₀def
  have hB₀nn : (0 : ℝ) ≤ B₀ := by
    rw [hB₀def]
    refine intervalIntegral.integral_nonneg (by norm_num) (fun x hx => ?_)
    have hx1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hx1 _)
  have hBbound : ∀ t : ℝ, ‖Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w‖ ≤ B₀ := by
    intro t
    have h1 : (0 : ℝ) < (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    have h2 : (0 : ℝ) < w.re := hw
    have h := norm_Beta_le (s := 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) (t := w) h1 h2
    rw [hB₀def]
    refine le_trans h (le_of_eq ?_)
    have hexp : ((1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re - 1) = (1 / 2 - σ) - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      have h1 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [h1]
      ring
    have hfun : (fun x : ℝ => x ^ ((1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re - 1)
        * (1 - x) ^ (w.re - 1))
        = fun x : ℝ => x ^ ((1 / 2 - σ) - 1) * (1 - x) ^ (w.re - 1) := by
      funext x
      rw [hexp]
    rw [hfun]
  set α : ℝ := w.re - 1 / 2 - σ with hαdef
  set K : ℝ := max ((1 / 3 : ℝ) ^ α) ((2 / 3 : ℝ) ^ α) with hKdef
  have hKnn : (0 : ℝ) ≤ K := by
    rw [hKdef]
    exact le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
  have hrpow : ∀ r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), r ^ α ≤ K := by
    intro r hr
    rw [hKdef]
    by_cases hα0 : 0 ≤ α
    · exact le_trans (Real.rpow_le_rpow (by linarith [hr.1]) hr.2 hα0) (le_max_right _ _)
    · push_neg at hα0
      exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1 hα0.le)
        (le_max_left _ _)
  set L : ℝ := 3 * max MΦ 0 * K * B₀ with hLdef
  have hmax : (0 : ℝ) ≤ max MΦ 0 := le_max_right _ _
  have hLnn : (0 : ℝ) ≤ L := by
    rw [hLdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hmax) hKnn) hB₀nn
  -- the dominating function is integrable
  have hDint : Integrable (fun p : ℝ × ℝ =>
      (C / (1 + p.2 ^ 2)) * (L * (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => (1 : ℝ)) p.1))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have ht : Integrable (fun t : ℝ => C / (1 + t ^ 2)) (volume : Measure ℝ) := by
      have h := integrable_inv_one_add_sq.const_mul C
      simpa only [div_eq_mul_inv, mul_comm] using h
    have hL1 : Integrable ((Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => L))
        (volume : Measure ℝ) := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
      exact MeasureTheory.integrableOn_const isCompact_Icc.measure_lt_top.ne (by simp)
    have hr : Integrable (fun r : ℝ => L * (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator
        (fun _ => (1 : ℝ)) r) ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
      have hL2 : Integrable (fun r : ℝ => (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator
          (fun _ => L) r) ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := hL1.integrableOn
      refine hL2.congr (Filter.Eventually.of_forall fun r => ?_)
      change (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => L) r
        = L * (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => (1 : ℝ)) r
      by_cases hr : r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)
      · rw [show (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => L) r = L from
            Set.indicator_of_mem hr _,
          show (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => (1 : ℝ)) r = 1 from
            Set.indicator_of_mem hr _]
        ring
      · rw [show (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => L) r = 0 from
            Set.indicator_of_notMem hr _,
          show (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => (1 : ℝ)) r = 0 from
            Set.indicator_of_notMem hr _,
          mul_zero]
    have hprod := Integrable.mul_prod hr ht
    refine hprod.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [mul_comm]
  have hmeasEq : (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))
      = ((volume : Measure ℝ).prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    rw [← MeasureTheory.Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (s := Set.Ioi (0 : ℝ)) (t := Set.univ)]
    simp
  have hpae : ∀ᵐ p : ℝ × ℝ ∂(((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume),
      (0 : ℝ) < p.1 := by
    rw [hmeasEq]
    filter_upwards [MeasureTheory.self_mem_ae_restrict
      (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact hp.1
  refine hDint.mono' hFmeas ?_
  filter_upwards [hpae] with p hp1
  by_cases hmem : p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)
  · have hφ : ‖(((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1‖ ≤ 3 * max MΦ 0 := norm_phi_le hMΦ hsupp p.1
    have hpow : ‖(p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ = p.1 ^ α := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp1]
      congr 1
      simp only [hαdef, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      have h1 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [h1]
      ring
    have hKb : p.1 ^ α ≤ K := hrpow p.1 hmem
    have hBb : ‖Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) w‖ ≤ B₀ := hBbound p.2
    have hMb : ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤ C / (1 + p.2 ^ 2) := hC p.2
    have hpow0 : (0 : ℝ) ≤ p.1 ^ α := Real.rpow_nonneg hp1.le _
    have hφ : ‖(((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹‖ * ‖Φ p.1‖ ≤ 3 * max MΦ 0 := by
      rw [← norm_mul]
      exact norm_phi_le hMΦ hsupp p.1
    have hind : (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => (1 : ℝ)) p.1 = 1 :=
      Set.indicator_of_mem hmem _
    rw [outerKernel]
    simp only [norm_mul]
    rw [hpow, hind, mul_one]
    calc ‖(((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹‖ * ‖Φ p.1‖
          * (‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖
            * (p.1 ^ α * ‖Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) w‖))
        ≤ (3 * max MΦ 0) * ((C / (1 + p.2 ^ 2)) * (K * B₀)) := by
          refine mul_le_mul hφ ?_ (by positivity) (by positivity)
          exact mul_le_mul hMb (mul_le_mul hKb hBb (norm_nonneg _) hKnn)
            (mul_nonneg hpow0 (norm_nonneg _)) (by positivity)
      _ = (C / (1 + p.2 ^ 2)) * L := by
          rw [hLdef]
          ring
  · have hz : (((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1 = 0 := by
      by_contra h
      have hΦ : Φ p.1 ≠ 0 := by
        intro h0
        exact h (by rw [h0, mul_zero])
      exact hmem ⟨(hsupp p.1 hΦ).1.le, (hsupp p.1 hΦ).2.le⟩
    have hind0 : (Set.Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => (1 : ℝ)) p.1 = 0 :=
      Set.indicator_of_notMem hmem _
    rw [outerKernel, hz, zero_mul, norm_zero, hind0, mul_zero]
    positivity

end BandCollapse
