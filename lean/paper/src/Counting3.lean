import Counting2
import Mathlib

/-!
# Proposition 3.5: the exact count of the plus-class family

The plus class is `n = m + kN`.  For `k >= 1` the two sides are automatically
distinct, so the family is in bijection with the set of first coordinates
`m` with `m + kN <= X`, whose cardinality is `X - kN`.  The mirror class
`m = n + kN` has the same count by the symmetry `(m, n) |-> (n, m)`; it is
not formalized separately.

Together with `card_minusFamily` this gives the exact cardinality of the
families into which the admissible set decomposes in the super-linear regime.
-/

namespace BandCollapse

/-- **The plus-class family `n = m + kN`.** -/
def plusFamily (N k X : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p : ℕ × ℕ => p.2 = p.1 + k * N)

/-- **The exact count of the plus-class family.** -/
theorem card_plusFamily {N k X : ℕ} (_hk : 0 < k) :
    (plusFamily N k X).card = X - k * N := by
  unfold plusFamily
  rw [show (X - k * N) = (Finset.Icc 1 (X - k * N)).card from by simp]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨m, n⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum⟩ := hp
    exact ⟨hm1, by omega⟩
  · rintro ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have h1 : m₁ = m₂ := heq
    have hn1 : n₁ = m₁ + k * N := hp₁.2
    have hn2 : n₂ = m₂ + k * N := hp₂.2
    simp [h1, hn1, hn2]
  · rintro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨(m, m + k * N), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hm.1, by omega⟩, ⟨by omega, by omega⟩⟩, trivial⟩, by simp⟩

end BandCollapse