import MellinPow9

namespace BandCollapse

open MeasureTheory

/-- **The inner single-contour form over `Ioc 0 r`** (the shape produced by
`mellin_C0C_rewrite`); the endpoint `r` is null. -/
theorem inner_eq_beta_contour_Ioc {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ} {r : ℝ}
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
    (∫ u in Set.Ioc (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((((Real.sqrt u : ℝ) : ℂ))⁻¹ * Φ u))
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Complex.betaIntegral (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact inner_eq_beta_contour hr hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
    hσ2 hw

/-- **`phi` is bounded**, because `Phi` is supported in `[1/3, 2/3]` and `r^(-1/2) <= sqrt 3`
there. -/
theorem norm_phi_le {Φ : ℝ → ℂ} {MΦ : ℝ} (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    ∀ r : ℝ, ‖(((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r‖ ≤ 3 * max MΦ 0 := by
  intro r
  by_cases hr : Φ r = 0
  · simp [hr]
  · have hmem := hsupp r hr
    have hr0 : (0 : ℝ) < r := by linarith [hmem.1]
    have hs : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hsr : (1 : ℝ) ≤ Real.sqrt r * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (le_of_lt hr0)]
      rw [Real.one_le_sqrt]
      nlinarith [hmem.1]
    have hbound : ‖(((Real.sqrt r : ℝ)) : ℂ)⁻¹‖ ≤ 3 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have h1 : (1 : ℝ) / Real.sqrt r ≤ Real.sqrt 3 := by
        rw [div_le_iff₀ hs]
        nlinarith [hsr]
      have h2 : Real.sqrt 3 ≤ 3 := by
        have h : Real.sqrt 3 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
        simpa using h
      calc (Real.sqrt r)⁻¹ = 1 / Real.sqrt r := by ring
        _ ≤ Real.sqrt 3 := h1
        _ ≤ 3 := h2
    calc ‖(((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r‖ = ‖(((Real.sqrt r : ℝ)) : ℂ)⁻¹‖ * ‖Φ r‖ := norm_mul _ _
      _ ≤ 3 * MΦ := mul_le_mul hbound (hMΦ r) (norm_nonneg _) (by positivity)
      _ ≤ 3 * max MΦ 0 := by
          have : MΦ ≤ max MΦ 0 := le_max_left _ _
          nlinarith [this]

end BandCollapse
