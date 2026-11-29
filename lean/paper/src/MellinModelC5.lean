import MellinModelC4
import MellinInversion1
import Mathlib.Analysis.MellinInversion

namespace BandCollapse

open MeasureTheory

/-- **Normalisation of `mellinInv` to complex multiplication.**

Mathlib's definition uses real scalar multiplication `(1/(2 pi)) • (...)`, which after unfolding
becomes `algebraMap R C`, not the `ofReal` coercion that appears in every target.  This lemma
fixes the shape once and for all:

  mellinInv sigma f u = (1/(2 pi)) * INT_y u^(-(sigma + iy)) f(sigma + iy). -/
theorem mellinInv_eq (σ : ℝ) (f : ℂ → ℂ) (u : ℝ) :
    mellinInv σ f u
      = (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          (u : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * f ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  unfold mellinInv
  rw [Complex.real_smul]
  congr 1
  push_cast
  ring

/-- **`phi(u) = u^(-1/2) Phi(u)` as a contour integral with exponent `-1/2-s`.**

  phi(u) = (1/2pi) ∫_t u^(-1/2-(sigma+it)) PhiTilde(sigma+it) dt. -/
theorem phi_eq_contour {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {u : ℝ} (hu : 0 < u)
    (hσ : 1 ≤ σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    ((Real.sqrt u : ℝ) : ℂ)⁻¹ * Φ u
      = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hu0 : (u : ℂ) ≠ 0 := by
    intro h
    have : u = 0 := by exact_mod_cast h
    linarith
  have hsqrt : ((Real.sqrt u : ℝ) : ℂ)⁻¹ = (u : ℂ) ^ (-(1 / 2) : ℂ) := by
    have h1 : ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow]
      exact Complex.ofReal_cpow hu.le (1 / 2)
    rw [h1, ← Complex.cpow_neg]
    congr 1
    push_cast
    ring
  rw [← mellinInversion_of_window (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ)
    hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hu]
  rw [mellinInv_eq]
  rw [hsqrt]
  rw [show (u : ℂ) ^ (-(1 / 2) : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (u : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * mellin Φ ((σ : ℂ) + (y : ℂ) * Complex.I))
      = (1 / (2 * (Real.pi : ℂ))) * ((u : ℂ) ^ (-(1 / 2) : ℂ) *
        ∫ y : ℝ, (u : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * mellin Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) by ring]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show (u : ℂ) ^ (-(1 / 2) : ℂ) * ((u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
      * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
    = (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I))
      * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
  rw [← mul_assoc, ← Complex.cpow_add _ _ hu0]
  congr 2

end BandCollapse
