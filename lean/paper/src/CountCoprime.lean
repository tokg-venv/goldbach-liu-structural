import Paper
import PNCount
import Mathlib

/-!
# Proposition 3.5: the linear regime, with coprimality

`card_linear_regime` counts the admissible pairs in the linear regime without
coprimality; in that regime they are the graph of `m |-> N - m` over the window
`[N - X, X]`.  Imposing coprimality restricts the window, and coprimality of `m` and
of `N - m` with `N` agree by `Nat.coprime_self_sub_left`.

This is the count behind the `e^s` term of Proposition 3.5.  The `e^{2s}` asymptotic
needs the higher families and is not done. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **Coprimality of the mirror.** -/
theorem coprime_sub_of_coprime {N m : ℕ} (hmN : m ≤ N) (h : Nat.Coprime m N) :
    Nat.Coprime (N - m) N :=
  (Nat.coprime_self_sub_left hmN).mpr h


/-- **The linear-regime count with coprimality.** -/
theorem card_linear_regime_coprime {N X : ℕ} (hN : 0 < N) (hX : X < N) :
    ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)).card
      = ((Finset.Icc (N - X) X).filter
          (fun m => m ≠ N - m ∧ Nat.Coprime m N)).card := by
  have hcongr : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
      (((p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)
        ↔ (p.1 + p.2 = N ∧ p.1 ≠ p.2 ∧ Nat.Coprime p.1 N)) := by
    rintro ⟨m, n⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩ := hp
    constructor
    · rintro ⟨(h | h), hne, hcop⟩
      · exact absurd h (plus_class_empty_of_lt hX hm2 hn2 hne)
      · exact ⟨minus_class_eq hN hX hm1 hm2 hn1 hn2 h, hne, hcop⟩
    · rintro ⟨hsum, hne, hcop⟩
      exact ⟨Or.inr (by rw [hsum]; exact Nat.mod_self N), hne, hcop⟩
  rw [Finset.filter_congr hcongr]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨m, n⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum, hne, hcop⟩ := hp
    exact ⟨⟨by omega, hm2⟩, by omega, hcop⟩
  · rintro ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have h1 : m₁ = m₂ := heq
    have hn1 : n₁ = N - m₁ := by omega
    have hn2 : n₂ = N - m₂ := by omega
    simp [h1, hn1, hn2]
  · rintro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hlo, hhi⟩, hne, hcop⟩ := hm
    refine ⟨(m, N - m), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨?_, hhi⟩, ⟨?_, ?_⟩⟩, ⟨?_, hne, hcop⟩⟩
    · omega
    · omega
    · omega
    · rw [Nat.add_sub_of_le (by omega)]

end BandCollapse