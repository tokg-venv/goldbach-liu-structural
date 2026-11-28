import PNGram3
import Mathlib

/-!
# Proposition 3.2: one entry of P_N's Gram matrix, distributed

The distributed form of the single-entry expansion: the coefficient and the
`2/phi(N)` are moved *inside* the character sum.  The proof is `ring` to
commute the constant past the coefficient, then `Finset.mul_sum` to move the
coefficient inside -- no `conv` and no `sum_congr` needed. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **One entry, with everything distributed inside the character sum.** -/
theorem PN_entry_distributed {N : ℕ} [NeZero N] (c d : ℂ) (s z : ℂ) :
    c * (starRingEnd ℂ) d * PN N s z
      = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            c * (starRingEnd ℂ) d *
              (if χ.Odd then gchi N χ s * (starRingEnd ℂ) (gchi N χ z)
               else (0 : ℂ)) := by
  rw [PN_def']
  rw [show c * (starRingEnd ℂ) d * ((2 / (Nat.totient N : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then gchi N χ s * (starRingEnd ℂ) (gchi N χ z) else (0 : ℂ)))
      = (2 / (Nat.totient N : ℂ)) * (c * (starRingEnd ℂ) d *
        ∑ χ : DirichletCharacter ℂ N,
          (if χ.Odd then gchi N χ s * (starRingEnd ℂ) (gchi N χ z) else (0 : ℂ)))
    from by ring]
  congr 1
  rw [Finset.mul_sum]


/-- **The double sum, entrywise.**  The Gram identity's left-hand side, with
each entry replaced by its distributed character sum. -/
theorem PN_gram_entrywise {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j))
      = ∑ i : ι, ∑ j : ι, (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            c i * (starRingEnd ℂ) (c j) *
              (if χ.Odd then gchi N χ (s i) * (starRingEnd ℂ) (gchi N χ (s j))
               else (0 : ℂ)) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact PN_entry_distributed (c i) (c j) (s i) (s j)

end BandCollapse