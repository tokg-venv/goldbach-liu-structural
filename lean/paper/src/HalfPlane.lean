import LogBound
import Mathlib

/-!
# The half-plane where a Dirichlet series is holomorphic

The vertical half-plane `Re y > r` is open -- one of the hypotheses of
`hasDerivAt_tsum_of_isPreconnected`.  Convexity and preconnectedness are the
other two and are not done: the convexity proof kept failing in `linarith`
after rewriting the real part of `a * x + b * y`, which suggests the rewrite is
producing a shape the arithmetic cannot use.  `convex_Ioi` preimaged along
`Complex.reCLM` is the route not yet tried.

`Re y > r` is also convex because it is the preimage of an interval under a real
linear map, so the remaining work is rewriting, not mathematics.

-/

open MeasureTheory

namespace BandCollapse

/-- **`Re y > r` is open.** -/
theorem isOpen_re_gt (r : ℝ) : IsOpen {y : ℂ | r < y.re} :=
  isOpen_lt continuous_const Complex.continuous_re

end BandCollapse