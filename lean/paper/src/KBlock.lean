import Beta5
import Kminus
import Mathlib

/-!
# The K-block identity: the signed sum of (4.2) is `h^(-w) K_-`

Li--Liu Lemma 4.1: the three integrals of (4.2), signed `+, +, -`, sum to
`h^(-s-z) K_-(s,z)` where `K_-` is the signed sum of the three Beta
functions.  This is the identity that Hexagon's K-block integrates against.

## A note on the convergence domain

The paper states (4.2) for `Re s, Re z < 1/2` and `Re (s+z) > 0`, where all
three integrals converge absolutely.  The Lean statements below carry only
`0 < h`.  This is consistent because Mathlib's Bochner integral of a
non-integrable function is zero, and both sides vanish together outside the
convergence domain -- the Beta identities and `betaIntegral_scaled` are
themselves stated without convergence hypotheses for the same reason.  On the
paper's domain the statement is exactly the paper's; off it, both sides are
zero. -/

open MeasureTheory

namespace BandCollapse

/-- **The three integrals of (4.2), signed `+, +, -`, equal `h^(-w) K_-`.** -/
theorem signed_sum_eq_Kminus {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0:ℝ),
        (x : ℂ) ^ (-(1 / 2) - s) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - z))
      + (∫ x in Set.Ioi (0:ℝ),
          (x : ℂ) ^ (-(1 / 2) - z) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - s))
      - (∫ x in (0:ℝ)..h,
          (x : ℂ) ^ (-(1 / 2) - s) * ((h : ℂ) - x) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) * Kminus s z := by
  rw [beta_identity_first hh, beta_identity_second hh, beta_identity_third hh]
  unfold Kminus Beta
  ring

/-- **`K_-` is the signed sum of the three Beta functions**, restated for
reading off the values. -/
theorem Kminus_eq {s z : ℂ} :
    Kminus s z = Complex.betaIntegral (1 / 2 - s) (s + z)
      + Complex.betaIntegral (1 / 2 - z) (s + z)
      - Complex.betaIntegral (1 / 2 - s) (1 / 2 - z) := rfl

end BandCollapse