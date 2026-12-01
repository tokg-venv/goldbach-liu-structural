import PNGram4
import Mathlib

/-!
# Proposition 3.2: the Gram identity, character by character

For a fixed character, the double sum of the entrywise terms is exactly the
product of the two partial sums (or zero when the character is even).  This is
`sum_mul_sum_conj` read backwards, and it is what makes the Gram identity a
sum of squared norms. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **The Gram identity, one character at a time.** -/
theorem PN_gram_chi {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) (χ : DirichletCharacter ℂ N) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) *
        (if χ.Odd then gchi N χ (s i) * (starRingEnd ℂ) (gchi N χ (s j))
         else (0 : ℂ)))
      = if χ.Odd then
          (∑ i : ι, c i * gchi N χ (s i)) *
            (starRingEnd ℂ) (∑ j : ι, c j * gchi N χ (s j))
        else (0 : ℂ) := by
  by_cases h : χ.Odd
  · simp only [h, ite_true]
    rw [sum_mul_sum_conj]
  · simp only [h, ite_false]
    simp

end BandCollapse