import BetaIdentity
import Mathlib

/-!
# The model kernel `K_-` of Li--Liu Lemma 4.1

From the primary source: the three integrals of (4.2), signed `+, +, -`,
sum to `h^(-s-z) K_-(s,z)`.  This pins `K_-` to be the signed sum of the
three Beta functions, which is how it is defined here.

All three integrals of (4.2) are now proved: the `(0,h)` one is
`beta_identity_third` (BetaIdentity.lean), and the two over `(0,inf)` are
`beta_identity_first` and `beta_identity_second` (Beta5.lean).  An earlier
version of this comment said two of them were still open; that was true when
the file was written and is recorded here so the correction is not silent.
-/

namespace BandCollapse

/-- **The model kernel `K_-`**: the signed sum, with signs `+, +, -`, of the
three Beta functions appearing in (4.2). -/
noncomputable def Kminus (s z : ℂ) : ℂ :=
  Beta (1 / 2 - s) (s + z) + Beta (1 / 2 - z) (s + z)
    - Beta (1 / 2 - s) (1 / 2 - z)

/-- **`K_-` is symmetric** in its two arguments.  The first two terms
exchange, and the third is symmetric by `Beta_comm`. -/
theorem Kminus_comm (s z : ℂ) : Kminus s z = Kminus z s := by
  unfold Kminus
  rw [show s + z = z + s from by ring]
  rw [Beta_comm (1 / 2 - s) (1 / 2 - z)]
  ring

end BandCollapse
