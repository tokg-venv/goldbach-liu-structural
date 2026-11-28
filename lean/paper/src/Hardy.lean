import Plancherel4
import Rescale
import Weight
import Mathlib

/-!
# Li--Liu Lemma 5.2: the isometry (5.3)

For `psi` smooth with compact support and any real `x`, the squared norm of
`U_H psi` on the vertical line `Re s = x`, measured in `t`, equals the
weighted squared norm of `psi`:

  int_t |(U_H psi)(x + it)|^2 dt = int_tau |psi tau|^2 exp (2 x tau) dtau.

This is (5.3).  The proof composes three earlier results: `UH_line_rescale`
identifies the left-hand side with the integral of the squared Fourier
transform of `f_x = psi * exp (x .)` (the `2 pi` cancelling),
`plancherel_schwartz` evaluates that integral because `f_x` is Schwartz, and
`norm_sq_mul_exp` identifies the result with the weight. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **The isometry (5.3) of Lemma 5.2.** -/
theorem hardy_isometry {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ)
    (hsupp : HasCompactSupport ψ) (x : ℝ) :
    (∫ t : ℝ, ‖UH ψ (x + t * Complex.I)‖ ^ 2)
      = ∫ τ : ℝ, ‖ψ τ‖ ^ 2 * Real.exp (2 * x * τ) := by
  rw [UH_line_rescale]
  have hfun : (fun τ : ℝ => ψ τ * Complex.exp ((x : ℂ) * (τ : ℂ)))
      = ((schwartzMulExp hψ hsupp x) : ℝ → ℂ) := by
    funext τ
    simp [schwartzMulExp]
  rw [hfun]
  rw [← show ((𝓕 (schwartzMulExp hψ hsupp x) : SchwartzMap ℝ ℂ) : ℝ → ℂ)
      = 𝓕 (⇑(schwartzMulExp hψ hsupp x)) from rfl]
  rw [← plancherel_schwartz (schwartzMulExp hψ hsupp x)]
  congr 1
  ext τ
  simp only [schwartzMulExp]
  exact norm_sq_mul_exp ψ x τ

end BandCollapse