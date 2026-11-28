import Counting5
import Paper
import Mathlib

/-!
# Proposition 3.5: the linear regime count, assembled

In the linear regime `X < N` only the `k = 1` minus family survives.  The
image `minusImage N 1 X` of that family simplifies to the set of `m` with
`N - X <= m <= X` and `m != N - m`, which is exactly the set whose
cardinality `Paper.card_linear_regime` computes.  Together with
`Counting2.card_minusFamily` this gives the count of the admissible pairs in
the linear regime in one chain. -/

namespace BandCollapse

/-- **The image of the `k = 1` minus family in the linear regime.** -/
theorem minusImage_one_eq {N X : ℕ} (hX : X < N) :
    minusImage N 1 X = (Finset.Icc (N - X) X).filter (fun m => m ≠ N - m) := by
  unfold minusImage
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.one_mul]
  constructor
  · rintro ⟨⟨hm1, hm2⟩, h1, h2, hne⟩
    exact ⟨⟨by omega, hm2⟩, hne⟩
  · rintro ⟨⟨hm1, hm2⟩, hne⟩
    exact ⟨⟨by omega, hm2⟩, by omega, by omega, hne⟩

/-- **The chain, in the linear regime.**  The `k = 1` minus family has the
cardinality that `card_linear_regime` gives for the admissible pairs. -/
theorem card_minusFamily_one_eq_card_linear {N X : ℕ} (hN : 0 < N) (hX : X < N) :
    (minusFamily N 1 X).card
      = ((Finset.Icc (N - X) X).filter (fun m => m ≠ N - m)).card := by
  rw [card_minusFamily hN, minusImage_one_eq hX]

end BandCollapse