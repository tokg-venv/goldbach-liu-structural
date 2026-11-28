import PNGram
import Mathlib

/-!
# Proposition 3.2: the product of the two partial sums

The algebraic identity behind the Gram representation: a product of the two
partial character sums expands into the double sum of the products. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **The product of the two partial sums.** -/
theorem sum_mul_sum_conj {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) (χ : DirichletCharacter ℂ N) :
    ((∑ i : ι, c i * gchi N χ (s i)) *
        (starRingEnd ℂ) (∑ j : ι, c j * gchi N χ (s j)))
      = ∑ i : ι, ∑ j : ι,
          c i * (starRingEnd ℂ) (c j) *
            (gchi N χ (s i) * (starRingEnd ℂ) (gchi N χ (s j))) := by
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul]
  ring

end BandCollapse