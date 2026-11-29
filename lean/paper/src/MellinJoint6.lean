import MellinJoint5
import ContourFubini

namespace BandCollapse

open MeasureTheory

/-- **The contour integral exchanges with the first Mellin factor.**

This is the first of the two exchanges needed by (7.8): the contour integral in `t` moves
inside the `x`-integral that defines the first Mellin factor.  The hypothesis is joint
integrability, which is `contour_integrand_joint_integrable` restricted to the contour
interval in `t`. -/
theorem contour_exchange_x {Φ : ℝ → ℂ} {M₂ MΦ η u β C₀ a b : ℝ}
    (hab : a ≤ b) (hu : 1 ≤ u) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ)
    (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hK : ∀ t : ℝ, ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖ ≤ C₀)
    (hK0 : 0 ≤ C₀)
    (hKmeas : Measurable (fun t : ℝ => Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I))) :
    (∫ t in a..b, ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x * mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I))
      = ∫ x in Set.Ioi (0 : ℝ), ∫ t in a..b, (x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x * mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) := by
  have hjoint := contour_integrand_joint_integrable (Φ := Φ) (M₂ := M₂) (MΦ := MΦ)
    (η := η) (u := u) (β := β) (C₀ := C₀) hu hMΦ hcont hM₂ hsupp₂ hsupp hsupp'
    hdiff hcd hdiff' hcd' hK hK0 hKmeas
  have hres : Integrable (Function.uncurry (fun (t : ℝ) (x : ℝ) => (x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x * mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine hjoint.mono_measure ?_
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  exact contour_swap_integral hab hres

end BandCollapse
