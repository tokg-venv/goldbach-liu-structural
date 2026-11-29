import MellinPow6
import MellinModelC4

namespace BandCollapse

open MeasureTheory

/-- **The inner Beta integral as a set integral over `Ioo 0 r`.** -/
theorem inner_beta_Ioo {s w : ℂ} {r : ℝ} (hr : 0 < r) :
    (∫ u in Set.Ioo (0 : ℝ) r,
        ((u : ℂ) ^ (-(1 / 2) - s)) * (((r - u : ℝ)) : ℂ) ^ (w - 1))
      = (r : ℂ) ^ (w - 1 / 2 - s) * Complex.betaIntegral (1 / 2 - s) w := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
  exact inner_beta hr

/-- **The `t <-> u` exchange inside `Ctilde0`.**  This is `integral_integral_swap` applied to
the joint integrability of round 62. -/
theorem inner_swap {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) :
    (∫ t : ℝ, ∫ u in Set.Ioo (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1)
          * ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
      = ∫ u in Set.Ioo (0 : ℝ) r, ∫ t : ℝ,
        (((r - u : ℝ)) : ℂ) ^ (w - 1)
          * ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hint := inner_integrand_joint_integrable (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ)
    (w := w) (r := r) hr hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hσ2 hw
  exact MeasureTheory.integral_integral_swap hint

end BandCollapse
