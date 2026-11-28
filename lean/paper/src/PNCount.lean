import PNRank
import Mathlib

/-!
# Every Dirichlet character takes `-1` to `+1` or `-1`

`chi(-1)^2 = chi(1) = 1`, so `chi(-1)` is a square root of unity; over `Complex`
that means `+1` or `-1`.  This is what makes the odd/even distinction a dichotomy,
and it is the counting step behind Proposition 3.2's rank bound. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **`chi(-1)^2 = 1`.** -/
theorem neg_one_sq_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, show (-1 : ZMod N) * -1 = 1 by ring, map_one]

/-- **`chi(-1)` is `1` or `-1`.** -/
theorem neg_one_char_eq_one_or {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq := neg_one_sq_char χ
  have hfac : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · left; linear_combination h
  · right; linear_combination h


/-- **Even and odd exhaust the characters.**  `chi(-1) = 1` is exactly `not chi.Odd`.
-/
theorem even_iff_not_odd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ↔ ¬χ.Odd := by
  constructor
  · intro h hc
    rw [DirichletCharacter.Odd] at hc
    rw [h] at hc
    norm_num at hc
  · intro hc
    rcases neg_one_char_eq_one_or χ with h1 | h1
    · exact h1
    · exact absurd h1 hc

end BandCollapse