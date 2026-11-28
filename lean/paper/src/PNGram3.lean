import PNGram2
import Mathlib

/-!
# Proposition 3.2: one entry of the Gram matrix

The left half of the Gram representation, with the coefficient kept outside
the character sum: `c conj(d) P_N(s,z)` is `c conj(d)` times `(2/phi(N))`
times the character sum.  Combined with `sum_mul_sum_conj` this gives the
full identity. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **One entry of the Gram matrix, expanded.** -/
theorem PN_entry_expand {N : ℕ} [NeZero N] (c d : ℂ) (s z : ℂ) :
    c * (starRingEnd ℂ) d * PN N s z
      = c * (starRingEnd ℂ) d * ((2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then gchi N χ s * (starRingEnd ℂ) (gchi N χ z)
            else (0 : ℂ)) := by
  rw [PN_def']

end BandCollapse