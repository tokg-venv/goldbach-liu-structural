import DerivBound
import Dirichlet2
import Mathlib

/-!
# The `n = 0` term of the termwise derivative of a Dirichlet series

When the coefficient at zero vanishes, both the termwise derivative and its
value collapse to the constant function zero, so the differentiability at that
term is trivial.  This is the case that `hasDerivAt_cpow_neg` cannot cover,
because `0` is not invertible. -/

open MeasureTheory

namespace BandCollapse

/-- The `n = 0` term of the termwise derivative. -/
theorem hasDerivAt_dirichlet_zero (a : ℕ → ℂ) (h0 : a 0 = 0) (y : ℂ) :
    HasDerivAt (fun w : ℂ => a 0 * (0 : ℂ) ^ ((-1 : ℂ) * w))
      (a 0 * ((0 : ℂ) ^ ((-1 : ℂ) * y) * Complex.log (0 : ℂ) * (-1))) y := by
  have hz : (fun w : ℂ => a 0 * (0 : ℂ) ^ ((-1 : ℂ) * w)) = fun _ => (0 : ℂ) := by
    funext w
    rw [h0, zero_mul]
  rw [hz]
  have hz' : a 0 * ((0 : ℂ) ^ ((-1 : ℂ) * y) * Complex.log (0 : ℂ) * (-1)) = 0 := by
    rw [h0, zero_mul]
  rw [hz']
  exact hasDerivAt_const y (0 : ℂ)

end BandCollapse