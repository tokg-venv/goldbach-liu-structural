import Plancherel2
import Mathlib

/-!
# The weighted norm of the vertical-line function

For the identifications of the isometry (5.3): the pointwise squared norm of
`tau |-> psi tau * exp (x tau)` is `||psi tau||^2 * exp (2 x tau)`, which is
the weight appearing on the right-hand side of (5.3). -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **The squared norm of the weighted function.** -/
theorem norm_sq_mul_exp (ψ : ℝ → ℂ) (x τ : ℝ) :
    ‖ψ τ * Complex.exp ((x : ℂ) * (τ : ℂ))‖ ^ 2
      = ‖ψ τ‖ ^ 2 * Real.exp (2 * x * τ) := by
  rw [norm_mul, Complex.norm_exp, mul_pow]
  have hre : (((x : ℂ) * (τ : ℂ))).re = x * τ := by
    rw [← Complex.ofReal_mul]
    simp
  rw [hre]
  have hsq : Real.exp (x * τ) ^ 2 = Real.exp (2 * x * τ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsq]

end BandCollapse