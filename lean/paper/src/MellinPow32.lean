import MellinPow31

namespace BandCollapse

open MeasureTheory

set_option maxHeartbeats 8000000

/-- **Integrability of the `(u,t)` J-side exchange kernel** (`hjJ`). -/
theorem integrable_hjJ {Φ : ℝ → ℂ} {MΦ M₂ σ : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hσw : 2 * σ = w.re) (hσ2 : σ < 1 / 2) (hw : 0 < w.re)
    (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    Integrable (Function.uncurry (fun u (t : ℝ) =>
        ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  have hMφnn : (0 : ℝ) ≤ 3 * max MΦ 0 := by
    have h : (0 : ℝ) ≤ max MΦ 0 := le_max_right _ _
    positivity
  have hφb : ∀ u : ℝ, ‖(((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u‖ ≤ 3 * max MΦ 0 :=
    norm_phi_le hMΦ hsupp
  have hφsupp : ∀ u : ℝ,
      (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro u hu
    have hΦ : Φ u ≠ 0 := by
      intro h0
      exact hu (by rw [h0, mul_zero])
    exact hsupp u hΦ
  obtain ⟨C, hC⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := σ) hσ hM₂ hsupp₂ hsupp
    hsupp' hdiff hcd hdiff' hcd'
  have hCnn : (0 : ℝ) ≤ C := by
    have h0 := hC 0
    have h' : ‖mellin Φ ((σ : ℂ) + (0 : ℝ) * Complex.I)‖ ≤ C := by simpa using h0
    exact le_trans (norm_nonneg _) h'
  set B₀ : ℝ := ∫ x in (0 : ℝ)..1, x ^ ((1 / 2 - σ) - 1) * (1 - x) ^ ((1 / 2 - σ) - 1)
    with hB₀
  have hB₀nn : (0 : ℝ) ≤ B₀ := by
    rw [hB₀]
    refine intervalIntegral.integral_nonneg (by norm_num) (fun x hx => ?_)
    have hx1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hx1 _)
  have hBbound : ∀ t : ℝ, ‖Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
      (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)‖ ≤ B₀ := by
    intro t
    have h1 : (0 : ℝ) < (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    have h2 : (0 : ℝ) < (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    have h := norm_Beta_le (s := 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
      (t := 1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w) h1 h2
    rw [hB₀]
    refine le_trans h (le_of_eq ?_)
    have hfun : (fun x : ℝ => x ^ ((1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re - 1)
        * (1 - x) ^ ((1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w).re - 1))
        = fun x : ℝ => x ^ ((1 / 2 - σ) - 1) * (1 - x) ^ ((1 / 2 - σ) - 1) := by
      funext x
      have e1 : ((1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re - 1) = (1 / 2 - σ) - 1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        rw [hhalf]
        ring
      have e2 : ((1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w).re - 1)
          = (1 / 2 - σ) - 1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        rw [hhalf]
        have hw2 : w.re = 2 * σ := hσw.symm
        rw [hw2]
        ring
      rw [e1, e2]
    rw [hfun]
  have hmeas : AEStronglyMeasurable (Function.uncurry (fun u (t : ℝ) =>
      ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
        * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))))
    (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
    have hφm : Measurable (fun p : ℝ × ℝ =>
        ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) p.1)) :=
      (measurable_phi hcont.measurable).comp measurable_fst
    have hmell : Measurable (fun p : ℝ × ℝ =>
        mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      (by
        have hcc : Continuous (fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
          have hc : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
            continuous_mellin_vertical (c := σ / 2) (by positivity) hsupp hcont hMΦ (by linarith)
          exact hc.comp (by continuity)
        exact hcc.measurable)
    have hpow : Measurable (fun p : ℝ × ℝ =>
        (p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))) :=
      measurable_cpow_comp (Complex.measurable_ofReal.comp measurable_fst)
        (by
          have hcc : Continuous (fun p : ℝ × ℝ =>
              w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
            continuity
          exact hcc.measurable)
    have hbeta : Measurable (fun p : ℝ × ℝ =>
        Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))
          (1 / 2 + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) - w)) := by
      refine measurable_beta_both (α := ℝ × ℝ) ?_ ?_
      · have hcc : Continuous (fun p : ℝ × ℝ =>
            (1 / 2 : ℂ) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
          continuity
        exact hcc.measurable
      · have hcc : Continuous (fun p : ℝ × ℝ =>
            (1 / 2 : ℂ) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) - w) := by
          continuity
        exact hcc.measurable
    exact (hφm.mul (hmell.mul (hpow.mul hbeta))).aestronglyMeasurable
  set K₁ : ℝ := (1 / 3 : ℝ) ^ (σ - 1 / 2) with hK₁
  have hK₁nn : (0 : ℝ) ≤ K₁ := Real.rpow_nonneg (by norm_num) _
  have hind : Integrable ((Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)))
      (volume : Measure ℝ) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact MeasureTheory.integrableOn_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (by simp)
  have hA : Integrable (fun u : ℝ => (3 * max MΦ 0) * B₀ * K₁ *
      (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) u)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    (hind.const_mul ((3 * max MΦ 0) * B₀ * K₁)).mono_measure
      (MeasureTheory.Measure.restrict_le_self : ((volume : Measure ℝ).restrict
        (Set.Ioi (0 : ℝ))) ≤ (volume : Measure ℝ))
  have hB : Integrable (fun t : ℝ => C / (1 + t ^ 2)) (volume : Measure ℝ) := by
    have h := integrable_inv_one_add_sq.const_mul C
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hdom : Integrable (fun p : ℝ × ℝ => (3 * max MΦ 0) * B₀ * K₁ *
      (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.1
        * (C / (1 + p.2 ^ 2)))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
    hA.mul_prod hB
  refine hdom.mono' hmeas ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod
      (volume : Measure ℝ)), (0 : ℝ) < p.1 := by
    have hmp : (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))
        = (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
      conv_lhs => rw [← MeasureTheory.Measure.restrict_univ (μ := (volume : Measure ℝ))]
      rw [MeasureTheory.Measure.prod_restrict]
      simp
    rw [hmp, MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    filter_upwards with p hp
    exact hp.1
  filter_upwards [hae] with p hp
  have hAnnn : (0 : ℝ) ≤ 3 * max MΦ 0 * B₀ * K₁ *
      (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.1 := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hMφnn hB₀nn) hK₁nn) ?_
    by_cases hmem : p.1 ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
    · rw [Set.indicator_of_mem hmem]
      norm_num
    · rw [Set.indicator_of_notMem hmem]
  have hBnn : (0 : ℝ) ≤ C / (1 + p.2 ^ 2) := div_nonneg hCnn (by positivity)
  by_cases hφ0 : (((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1 = 0
  · have hz : Function.uncurry (fun u (t : ℝ) =>
        (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))) p = 0 := by
      simp only [Function.uncurry, hφ0, zero_mul]
    rw [hz, norm_zero]
    exact mul_nonneg hAnnn hBnn
  · have hmem := hφsupp p.1 hφ0
    rw [Set.indicator_of_mem hmem]
    have hKbound : p.1 ^ (σ - 1 / 2) ≤ K₁ := by
      rw [hK₁]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt hmem.1) (by linarith)
    have hnormeq : ‖(p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖
        = p.1 ^ (σ - 1 / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
      congr 1
      have hw2 : w.re = 2 * σ := hσw.symm
      have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hhalf, hw2]
      ring
    have hpowb : ‖(p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ ≤ K₁ :=
      hnormeq.trans_le hKbound
    have hmellbound : ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖
        ≤ C / (1 + p.2 ^ 2) := hC p.2
    calc ‖Function.uncurry (fun u (t : ℝ) =>
        (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))) p‖
        ≤ ‖(((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1‖
          * (‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖
            * (‖(p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖
              * ‖Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) - w)‖)) :=
          le_of_eq (by
            simp only [Function.uncurry]
            rw [norm_mul, norm_mul, norm_mul, norm_mul])
      _ ≤ (3 * max MΦ 0) * ((C / (1 + p.2 ^ 2)) * (K₁ * B₀)) := by
          refine mul_le_mul (hφb p.1) ?_ (mul_nonneg (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hMφnn
          refine mul_le_mul hmellbound ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBnn
          exact mul_le_mul hpowb (hBbound p.2) (norm_nonneg _) hK₁nn
      _ = 3 * max MΦ 0 * B₀ * K₁ * 1 * (C / (1 + p.2 ^ 2)) := by ring

end BandCollapse
