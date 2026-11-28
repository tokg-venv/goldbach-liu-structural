import PNGram5
import Mathlib

/-!
# Proposition 3.2: reordering the triple sum

The bookkeeping step of the Gram identity: bringing the character index to the
outside of the triple sum.  Two applications of `Finset.sum_comm`, the first
inside the outer `i` sum. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **Bringing `chi` to the outside of the triple sum.** -/
theorem PN_gram_reorder {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (X : ι → ι → DirichletCharacter ℂ N → ℂ) :
    (∑ i : ι, ∑ j : ι, ∑ χ : DirichletCharacter ℂ N, X i j χ)
      = ∑ χ : DirichletCharacter ℂ N, ∑ i : ι, ∑ j : ι, X i j χ := by
  calc (∑ i : ι, ∑ j : ι, ∑ χ : DirichletCharacter ℂ N, X i j χ)
      = ∑ i : ι, ∑ χ : DirichletCharacter ℂ N, ∑ j : ι, X i j χ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ χ : DirichletCharacter ℂ N, ∑ i : ι, ∑ j : ι, X i j χ := by
        rw [Finset.sum_comm]


/-- **The Gram identity.** -/
theorem PN_gram {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j))
      = ∑ χ : DirichletCharacter ℂ N, (2 / (Nat.totient N : ℂ)) *
          (if χ.Odd then
            (∑ i : ι, c i * gchi N χ (s i)) *
              (starRingEnd ℂ) (∑ j : ι, c j * gchi N χ (s j))
          else (0 : ℂ)) := by
  rw [PN_gram_entrywise]
  simp only [Finset.mul_sum]
  rw [PN_gram_reorder]
  refine Finset.sum_congr rfl (fun (χ : DirichletCharacter ℂ N) _ => ?_)
  have h := PN_gram_chi (N := N) c s χ
  rw [show (∑ i : ι, ∑ j : ι, (2 / (Nat.totient N : ℂ)) *
        (c i * (starRingEnd ℂ) (c j) *
          (if χ.Odd then gchi N χ (s i) * (starRingEnd ℂ) (gchi N χ (s j))
           else (0 : ℂ))))
      = (2 / (Nat.totient N : ℂ)) * (∑ i : ι, ∑ j : ι,
        c i * (starRingEnd ℂ) (c j) *
          (if χ.Odd then gchi N χ (s i) * (starRingEnd ℂ) (gchi N χ (s j))
           else (0 : ℂ))) from by
    rw [Finset.mul_sum]
    congr 1
    ext i
    rw [Finset.mul_sum]]
  rw [h]

end BandCollapse