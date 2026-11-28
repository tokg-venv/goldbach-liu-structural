import Beta
import Mathlib

/-!
# Li--Liu Lemma 4.1, equation (4.2): the three Beta identities

From the primary source (`docs/refs/LiLiu-conditional-Goldbach-2026-11.txt`,
line 1027).  For `h > 0`, `Re s, Re z < 1/2` and `Re (s + z) > 0`, with
`w = s + z`, the following converge absolutely:

    int_0^inf x^(-1/2-s) (x+h)^(-1/2-z) dx = h^(-w) B(1/2-s, w),
    int_0^inf x^(-1/2-z) (x+h)^(-1/2-s) dx = h^(-w) B(1/2-z, w),
    int_0^h   x^(-1/2-s) (h-x)^(-1/2-z) dx = h^(-w) B(1/2-s, 1/2-z).

The paper proves them by the substitutions `x = ht/(1-t)` and `x = ht`, which
reduce each to the Beta integral.  The third is Mathlib's
`Complex.betaIntegral_scaled` up to rewriting the exponents, and is proved
here.  The first two are integrals over `(0, inf)`, needing the Moebius
substitution on an improper integral; they are not proved yet.
-/

open MeasureTheory

namespace BandCollapse

/-- **The third Beta identity of (4.2).**  The integral over `(0,h)` is
`h^(-w) B(1/2-s, 1/2-z)`. -/
theorem beta_identity_third {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in (0 : ℝ)..h, (x : ℂ) ^ (-(1 / 2) - s) * ((h : ℂ) - x) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) * Complex.betaIntegral (1 / 2 - s) (1 / 2 - z) := by
  have e1 : (-(1 / 2) - s : ℂ) = (1 / 2 - s) - 1 := by ring
  have e2 : (-(1 / 2) - z : ℂ) = (1 / 2 - z) - 1 := by ring
  rw [e1, e2, Complex.betaIntegral_scaled (1 / 2 - s) (1 / 2 - z) hh]
  congr 1
  ring

end BandCollapse
