import Paper
import Mathlib

/-!
# Proposition 3.5: the exact count of the minus-class family

In the super-linear regime the admissible pairs split into families indexed
by `k`, one for each of `n = m + kN`, `m = n + kN` and `m + n = kN`.  The
counting in Proposition 3.5 is built from the exact cardinalities of these
families.  The minus-class family `m + n = kN` is computed here: it is in
bijection with the set of `m` whose partner `kN - m` also lies in `[1, X]`,
excluding the fixed point `m = kN - m`.

The linear-regime case is `card_linear_regime` in `Paper.lean`.  The
asymptotic of Proposition 3.5 needs a coprime count on these lines and is
not attempted here. -/

namespace BandCollapse

/-- **The minus-class family for a given `k`.** -/
def minusFamily (N k X : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
    (fun p : ℕ × ℕ => p.1 + p.2 = k * N ∧ p.1 ≠ p.2)

/-- The first-coordinate set of the minus-class family. -/
def minusImage (N k X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => 1 ≤ k * N - m ∧ k * N - m ≤ X ∧ m ≠ k * N - m)

/-- **The exact count of the minus-class family.** -/
theorem card_minusFamily {N k X : ℕ} (_hN : 0 < N) :
    (minusFamily N k X).card = (minusImage N k X).card := by
  unfold minusFamily minusImage
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨m, n⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum, hne⟩ := hp
    have hnm : n = k * N - m := Nat.eq_sub_of_add_eq (by rw [Nat.add_comm]; exact hsum)
    refine ⟨⟨hm1, hm2⟩, ?_, ?_, ?_⟩
    · rw [← hnm]; exact hn1
    · rw [← hnm]; exact hn2
    · rw [← hnm]; exact hne
  · rintro ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have h1 : m₁ = m₂ := heq
    have hn1 : n₁ = k * N - m₁ :=
      Nat.eq_sub_of_add_eq (by rw [Nat.add_comm]; exact hp₁.2.1)
    have hn2 : n₂ = k * N - m₂ :=
      Nat.eq_sub_of_add_eq (by rw [Nat.add_comm]; exact hp₂.2.1)
    simp [h1, hn1, hn2]
  · rintro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hm2⟩, h1, h2, hne⟩ := hm
    refine ⟨(m, k * N - m), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hm1, hm2⟩, ⟨h1, h2⟩⟩, by omega, hne⟩

end BandCollapse