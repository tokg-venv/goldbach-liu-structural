import Dirichlet2
import Mathlib

/-!
# Differentiability of Dirichlet series: the termwise derivative

`z |-> c^(-z)` written as `z |-> c^((-1) z)` so that it is `const_cpow` of the
linear map `w |-> (-1) w`; its derivative is `-c^(-z) log c`.  This is the
termwise ingredient for `hasDerivAt_tsum` from `Analysis/Calculus/SmoothSeries`.

Writing `-w` directly does not unify with what `hasDerivAt_id.neg` produces;
the linear form `(-1) * w` does. -/

open MeasureTheory

namespace BandCollapse

/-- **The derivative of `z |-> c^(-z)`.** -/
theorem hasDerivAt_cpow_neg {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    HasDerivAt (fun w : ℂ => c ^ ((-1 : ℂ) * w))
      (c ^ ((-1 : ℂ) * z) * Complex.log c * (-1)) z := by
  have h1 : HasDerivAt (fun w : ℂ => (-1 : ℂ) * w) ((1 : ℂ) * (-1)) z := by
    have h := (hasDerivAt_id z).const_mul (-1 : ℂ)
    simpa using h
  have h2 := h1.const_cpow (Or.inl hc)
  simpa using h2

end BandCollapse