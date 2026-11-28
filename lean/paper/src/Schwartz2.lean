import Schwartz
import Mathlib

/-!
# Smoothness of the weighted function

For `psi` smooth, `tau |-> psi tau * exp (x tau)` is smooth.  Together with
`Schwartz.hasCompactSupport_mul_exp` this makes the weighted function a
candidate Schwartz function, which is what the definability bridge for (5.3)
needs: Mathlib links the pointwise Fourier transform to the `L^2` one only
through `SchwartzMap.toLp_fourier_eq`. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **Smoothness survives the weighting.** -/
theorem contDiff_mul_exp {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ⊤ ψ) (x : ℝ) :
    ContDiff ℝ ⊤ ((ψ : ℝ → ℂ) * fun τ : ℝ => Complex.exp ((x : ℂ) * (τ : ℂ))) := by
  apply hψ.mul
  have h2 : ContDiff ℝ ⊤ (fun τ : ℝ => (x : ℂ) * (τ : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp h2

end BandCollapse