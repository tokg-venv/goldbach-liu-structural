import UHLine
import Mathlib

/-!
# Lemma 5.2: the rescaling in the isometry (5.3)

From the identification of `U_H psi` on a vertical line with a Fourier
transform, the change of variable `t = -2 pi xi` gives

  int_t |(U_H psi)(x + it)|^2 dt = int_xi |(F (tau |-> psi tau exp (x tau))) xi|^2 dxi

with no residual constant: the `2 pi` from the Jacobian cancels the square of
the `(2 pi)^(-1/2)` normalisation.  Applying Plancherel to the right-hand side
then gives (5.3),

  int_t |(U_H psi)(x + it)|^2 dt = int_tau |psi tau|^2 exp (2 x tau) dtau.

This file proves the rescaling. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- The squared norm of the normalisation constant. -/
theorem norm_sq_normalisation :
    ‖(1 / (Real.sqrt (2 * Real.pi) : ℂ))‖ ^ 2 = 1 / (2 * Real.pi) := by
  have hpos : (0:ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h1 : ‖(1 / (Real.sqrt (2 * Real.pi) : ℂ))‖ = 1 / Real.sqrt (2 * Real.pi) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  rw [h1, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- **The rescaling step of (5.3).** -/
theorem UH_line_rescale {ψ : ℝ → ℂ} {x : ℝ} :
    (∫ t : ℝ, ‖UH ψ (x + t * Complex.I)‖ ^ 2)
      = ∫ ξ : ℝ, ‖(𝓕 (fun τ : ℝ => ψ τ * Complex.exp (x * τ))) ξ‖ ^ 2 := by
  have hpt : ∀ t : ℝ, ‖UH ψ (x + t * Complex.I)‖ ^ 2
      = (1 / (2 * Real.pi)) *
        ‖(𝓕 (fun τ : ℝ => ψ τ * Complex.exp (x * τ))) (-(t / (2 * Real.pi)))‖ ^ 2 := by
    intro t
    rw [UH_apply_eq_fourier, norm_mul, mul_pow, norm_sq_normalisation]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hrw : ∀ a : ℝ, (-(a / (2 * Real.pi))) = a / (-(2 * Real.pi)) := by
    intro a
    ring
  simp_rw [hrw]
  have h := MeasureTheory.Measure.integral_comp_div
    (fun ξ : ℝ => ‖(𝓕 (fun τ : ℝ => ψ τ * Complex.exp (x * τ))) ξ‖ ^ 2) (-(2 * Real.pi))
  simp only [abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi), smul_eq_mul] at h
  rw [h]
  field_simp

end BandCollapse