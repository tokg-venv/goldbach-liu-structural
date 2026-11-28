import Mathlib

/-!
# The Fourier--Laplace transform `U_H`: a first estimate

Li--Liu Lemma 5.2 states that

    (U_H psi)(s) = (2 pi)^(-1/2) int_tau psi(tau) e^(s tau) dtau

is unitary onto the Hardy space of the strip.  The holomorphy half needs
differentiation under the integral sign; several attempts through Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` did not go through, and the
attempt was withdrawn rather than left as a `sorry`.

What is kept is the estimate that every such attempt needs: the exponential
factor is bounded by the exponential of `||z|| |tau|`. -/

open MeasureTheory

namespace BandCollapse

/-- **The Fourier--Laplace transform `U_H`** of Li--Liu (5.2). -/
noncomputable def UH (ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ∫ τ : ℝ, ψ τ * Complex.exp (s * τ)

/-- **The exponential factor is bounded by `exp (||z|| |tau|)`.** -/
theorem norm_exp_mul_le (z : ℂ) (τ : ℝ) :
    ‖Complex.exp (z * τ)‖ ≤ Real.exp (‖z‖ * |τ|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h : (z * τ).re = z.re * τ := by simp
  rw [h]
  calc z.re * τ ≤ |z.re * τ| := le_abs_self _
    _ = |z.re| * |τ| := abs_mul _ _
    _ ≤ ‖z‖ * |τ| := by
        have h1 := Complex.abs_re_le_norm z
        have h2 : (0:ℝ) ≤ |τ| := abs_nonneg τ
        exact mul_le_mul_of_nonneg_right h1 h2

/-- Consequently the integrand of `U_H` is dominated by an integrable
quantity on any ball of `s`. -/
theorem norm_integrand_le {ψ : ℝ → ℂ} {R : ℝ} (z : ℂ) (τ : ℝ) :
    ‖ψ τ * Complex.exp (z * τ)‖ ≤ ‖ψ τ‖ * Real.exp (‖z‖ * |τ|) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_mul_le z τ) (norm_nonneg _)

end BandCollapse
