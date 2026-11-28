import PNSymm
import Mathlib

/-!
# Proposition 3.2: the defining unfolding of P_N

`open Classical` is needed for `if chi.Odd` to appear in a *statement*: the
`Decidable` instance for `chi.Odd` is otherwise unavailable outside a `by
classical` block, and `PN`'s own definition uses one internally.  This was the
elaboration obstruction that stopped the Gram representation in an earlier
round. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **The defining unfolding of `P_N`.** -/
theorem PN_def' (N : ℕ) [NeZero N] (s z : ℂ) :
    PN N s z = (2 / (Nat.totient N : ℂ)) *
      ∑ χ : DirichletCharacter ℂ N,
        if χ.Odd then gchi N χ s * (starRingEnd ℂ) (gchi N χ z) else 0 :=
  rfl

end BandCollapse