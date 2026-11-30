import MellinPow33

namespace BandCollapse

open MeasureTheory

set_option maxHeartbeats 8000000

/-- **Integrability of the `(v,t)` J-side exchange kernel** (`hinnerJ` of
`mellin_J0C_contour`). -/
theorem integrable_hinnerJ {Φ : ℝ → ℂ} {MΦ M₂ σ : ℝ} {w : ℂ}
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
    ∀ u : ℝ, 0 < u → Integrable (Function.uncurry (fun v (t : ℝ) =>
        (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  intro u hu
  obtain ⟨C, hC⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := σ) hσ hM₂ hsupp₂ hsupp
    hsupp' hdiff hcd hdiff' hcd'
  have hCnn : (0 : ℝ) ≤ C := by
    have h0 := hC 0
    have h' : ‖mellin Φ ((σ : ℂ) + (0 : ℝ) * Complex.I)‖ ≤ C := by simpa using h0
    exact le_trans (norm_nonneg _) h'
  have hb : w.re - 1 ≤ 0 := by linarith
  have hab : (-(1 / 2) - σ) + (w.re - 1) < -1 := by linarith
  have hA : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2) - σ) * (u + v) ^ (w.re - 1))
      (Set.Ioi 0) (volume : Measure ℝ) :=
    integrableOn_rpow_mul_add_rpow (u := u) (a := -(1 / 2) - σ) (b := w.re - 1) hu
      (by linarith : -1 < -(1 / 2) - σ) hb hab
  have hB : Integrable (fun t : ℝ => C / (1 + t ^ 2)) (volume : Measure ℝ) := by
    have h := integrable_inv_one_add_sq.const_mul C
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (p.1 ^ (-(1 / 2) - σ) * (u + p.1) ^ (w.re - 1)) * (C / (1 + p.2 ^ 2)))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
    hA.mul_prod hB
  -- measurability
  have hmeas : AEStronglyMeasurable (Function.uncurry (fun v (t : ℝ) =>
      (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (((u + p.1 : ℝ)) : ℂ) ^ (w - 1)) :=
      measurable_cpow_comp
        (Complex.measurable_ofReal.comp (measurable_const.add measurable_fst)) measurable_const
    have h2 : Measurable (fun p : ℝ × ℝ =>
        (p.1 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))) :=
      measurable_cpow_comp (Complex.measurable_ofReal.comp measurable_fst) (by
        have hcc : Continuous (fun p : ℝ × ℝ =>
            -(1 / 2) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
          continuity
        exact hcc.measurable)
    have h3 : Measurable (fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      (by
        have hc : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
          continuous_mellin_vertical (c := σ / 2) (by positivity) hsupp hcont hMΦ (by linarith)
        have hcc : Continuous (fun p : ℝ × ℝ =>
            mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := hc.comp (by continuity)
        exact hcc.measurable)
    exact (h1.mul (h2.mul h3)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  have hae0 : ∀ᵐ p : ℝ × ℝ ∂(((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod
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
  filter_upwards [hae0] with p hp
  have hnormeq1 : ‖(((u + p.1 : ℝ)) : ℂ) ^ (w - 1)‖ = (u + p.1) ^ (w.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < u + p.1)]
    congr 1
    simp only [Complex.sub_re, Complex.one_re]
  have hnormeq2 : ‖(p.1 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖
      = p.1 ^ (-(1 / 2) - σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
    congr 1
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hnorm : ‖Function.uncurry (fun v (t : ℝ) =>
      (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))) p‖
      = (u + p.1) ^ (w.re - 1) * (p.1 ^ (-(1 / 2) - σ)
        * ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖) := by
    simp only [Function.uncurry]
    rw [norm_mul, norm_mul, hnormeq1, hnormeq2]
  rw [hnorm]
  have hmell := hC p.2
  have hpownn : (0 : ℝ) ≤ p.1 ^ (-(1 / 2) - σ) := Real.rpow_nonneg hp.le _
  have hubnn : (0 : ℝ) ≤ (u + p.1) ^ (w.re - 1) :=
    Real.rpow_nonneg (by linarith) _
  calc (u + p.1) ^ (w.re - 1) * (p.1 ^ (-(1 / 2) - σ)
        * ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖)
      ≤ (u + p.1) ^ (w.re - 1) * (p.1 ^ (-(1 / 2) - σ) * (C / (1 + p.2 ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hubnn
        exact mul_le_mul_of_nonneg_left hmell hpownn
    _ = (p.1 ^ (-(1 / 2) - σ) * (u + p.1) ^ (w.re - 1)) * (C / (1 + p.2 ^ 2)) := by ring

end BandCollapse
