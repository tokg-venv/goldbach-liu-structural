import LogBound
import Mathlib

/-!
# The half-plane where a Dirichlet series is holomorphic

The vertical half-plane `Re y > r` is open, convex and preconnected.  The
convexity goes through `convex_Ioi` preimaged along `Complex.reCLM`, which
avoids the arithmetic that kept failing on the direct `a • x + b • y` route. -/

open MeasureTheory

namespace BandCollapse

/-- **`Re y > r` is open.** -/
theorem isOpen_re_gt (r : ℝ) : IsOpen {y : ℂ | r < y.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- **`Re y > r` is convex.** -/
theorem convex_re_gt (r : ℝ) : Convex ℝ {y : ℂ | r < y.re} := by
  have h : {y : ℂ | r < y.re} = Complex.reCLM.toLinearMap ⁻¹' Set.Ioi r := by
    ext y
    simp
  rw [h]
  exact (convex_Ioi r).linear_preimage Complex.reCLM.toLinearMap

/-- **`Re y > r` is preconnected.** -/
theorem isPreconnected_re_gt (r : ℝ) : IsPreconnected {y : ℂ | r < y.re} :=
  (convex_re_gt r).isPreconnected

end BandCollapse