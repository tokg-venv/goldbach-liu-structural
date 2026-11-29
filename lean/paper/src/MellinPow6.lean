import MellinPow5

namespace BandCollapse

open MeasureTheory

/-- **Joint integrability of the (t,u) integrand of the exchange.**

The modulus of `(r-u)^(w-1) u^(-1/2-s) PhiTilde(s)` (with `s = sigma + it`) is bounded by
`(r-u)^(Re w - 1) u^(-1/2-sigma) * C/(1+t^2)`, which is `joint_dominated_integrable`;
measurability is `inner_integrand_continuousOn`.  The exponent conditions are `Re w > 0` and
`sigma < 1/2`. -/
theorem inner_integrand_joint_integrable {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hσ : 1 ≤ σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) :
    Integrable (fun p : ℝ × ℝ =>
        (((r - p.2 : ℝ)) : ℂ) ^ (w - 1)
          * ((p.2 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) r))) := by
  obtain ⟨C, hC⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := σ) hσ hM₂ hsupp₂ hsupp
    hsupp' hdiff hcd hdiff' hcd'
  have hCnn : (0 : ℝ) ≤ C := by
    have h0 := hC 0
    have h' : ‖mellin Φ ((σ : ℂ) + (0 : ℝ) * Complex.I)‖ ≤ C := by simpa using h0
    exact le_trans (norm_nonneg _) h'
  -- the dominating function, integrable on the Ioc product
  have hdomIoc : Integrable (fun p : ℝ × ℝ =>
      ((r - p.2) ^ (w.re - 1) * p.2 ^ (-(1 / 2) - σ)) * (C / (1 + p.1 ^ 2)))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) r))) := by
    refine joint_dominated_integrable ?_ ?_ hCnn hr
    · linarith
    · linarith
  have hle : ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) r)))
      ≤ ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) r))) :=
    MeasureTheory.Measure.prod_mono le_rfl
      (MeasureTheory.Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
  have hdom : Integrable (fun p : ℝ × ℝ =>
      ((r - p.2) ^ (w.re - 1) * p.2 ^ (-(1 / 2) - σ)) * (C / (1 + p.1 ^ 2)))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) r))) := hdomIoc.mono_measure hle
  -- measurability
  have hmble0 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (((r - p.2 : ℝ)) : ℂ) ^ (w - 1)
        * ((p.2 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I)))
        * mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I))
      (((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Ioo (0 : ℝ) r)) :=
    (inner_integrand_continuousOn (Φ := Φ) (MΦ := MΦ) (σ := σ) (w := w) (r := r) hσ hMΦ
      hcont hsupp).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioo)
  have hmeasEq : ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) r)))
      = ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Ioo (0 : ℝ) r) := by
    rw [← MeasureTheory.Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (s := Set.univ) (t := Set.Ioo (0 : ℝ) r)]
    simp
  rw [hmeasEq]
  rw [hmeasEq] at hdom
  refine hdom.mono' hmble0 ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict (MeasurableSet.univ.prod measurableSet_Ioo)]
    with p hp
  have hp2 : (0 : ℝ) < p.2 ∧ p.2 < r := hp.2
  have hu0 : (0 : ℝ) < p.2 := hp2.1
  have hrp : (0 : ℝ) < r - p.2 := by linarith [hp2.2]
  have hA : ‖(((r - p.2 : ℝ)) : ℂ) ^ (w - 1)‖ = (r - p.2) ^ (w.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hrp]
    congr 1
  have hB : ‖(p.2 : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I))‖
      = p.2 ^ (-(1 / 2) - σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    congr 1
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have hCb := hC p.1
  rw [norm_mul, norm_mul, hA, hB]
  have hAn : (0 : ℝ) ≤ (r - p.2) ^ (w.re - 1) := Real.rpow_nonneg hrp.le _
  have hBn : (0 : ℝ) ≤ p.2 ^ (-(1 / 2) - σ) := Real.rpow_nonneg hu0.le _
  have hCn : (0 : ℝ) ≤ C / (1 + p.1 ^ 2) := by
    have : (0 : ℝ) < 1 + p.1 ^ 2 := by positivity
    exact div_nonneg hCnn this.le
  refine le_trans (mul_le_mul (le_refl _) hCb (norm_nonneg _) (mul_nonneg hAn hBn)) ?_
  exact le_refl _

end BandCollapse
