import MellinPow11
import MellinPow12

namespace BandCollapse

open MeasureTheory

/-- **`Ctilde0` in single-contour form, with the exchange integrability discharged.**

  Ctilde0(w) = (1/2pi) ∫_t PhiTilde(s) PhiTilde(w-s) B(1/2-s, w) dt,   s = sigma + it,

for `phi(u) = u^(-1/2) Phi(u)`.  The only remaining hypothesis about the model function is the
measurability of the smooth kernel (carried as `hFmeas`, as in the earlier contour modules). -/
theorem mellin_C0C_contour' {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hint : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.1 : ℂ) ^ (w - 1)) * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) (p.2 - p.1))
          * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) p.2) else 0)
      (volume.prod volume))
    (hFmeas : AEStronglyMeasurable (outerKernel Φ σ w)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) :
    mellin (C0C ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u))) w
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
  exact mellin_C0C_contour (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) (w := w) hint
    (outer_integrand_joint_integrable (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) (w := w)
      hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hFmeas hσ2 hw)
    hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hσ2 hw

end BandCollapse
