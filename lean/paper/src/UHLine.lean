import UH
import Mathlib

/-!
# Lemma 5.2: `U_H` on a vertical line is a Fourier transform

For fixed real `x`, the value of `U_H psi` at `x + i t` is `(2 pi)^(-1/2)
times the Fourier transform of `tau |-> psi tau * exp (x tau)`, evaluated at
`-t/(2 pi)`.  This identification turns the isometry (5.3) into Plancherel.

The route is `Real.fourier_eq`, unfolded with the expected form given
explicitly -- without that, the elaboration leaves a stuck
`NormedSpace Real ?m` instance from the scalar multiplication. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **The identification.** -/
theorem UH_apply_eq_fourier {ψ : ℝ → ℂ} {x t : ℝ} :
    UH ψ (x + t * Complex.I)
      = (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        (𝓕 (fun τ : ℝ => ψ τ * Complex.exp (x * τ))) (-(t / (2 * Real.pi))) := by
  unfold UH
  rw [Real.fourier_eq]
  simp only [Circle.smul_def, Real.fourierChar_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  change ψ τ * Complex.exp ((x + t * Complex.I) * (τ : ℂ)) =
    (Complex.exp (↑(2 * Real.pi * -inner ℝ τ (-(t / (2 * Real.pi)))) * Complex.I)) *
      (ψ τ * Complex.exp (x * τ))
  have h1 : ((x + t * Complex.I) * (τ : ℂ)) = (x * τ) + ((t * τ) * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add]
  have hexp : (↑(2 * Real.pi * -inner ℝ τ (-(t / (2 * Real.pi)))) : ℂ) * Complex.I
      = ((t : ℂ) * ↑τ) * Complex.I := by
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast
    have hτ : (starRingEnd ℝ) τ = τ := star_trivial τ
    rw [hτ]
    field_simp
  rw [hexp]
  ring

end BandCollapse