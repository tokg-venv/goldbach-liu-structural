import Counting3
import Counting
import Mathlib

/-!
# Proposition 3.5: the decomposition of the admissible set

An admissible pair `(m, n)` with `m != n` satisfies `n = m mod N` or
`m + n = 0 mod N`.  Each case puts it in exactly one of three families:
`n = m + kN`, `m = n + kN` or `m + n = kN`, for some `k > 0`.  This is the
decomposition whose family cardinalities were computed in `Counting2` and
`Counting3`. -/

namespace BandCollapse

/-- **Every admissible pair lies in one of the three families.** -/
theorem admissible_decomposition {N m n : ℕ} (hmn : m ≠ n)
    (h : n ≡ m [MOD N] ∨ (m + n) % N = 0) :
    ∃ k : ℕ, 0 < k ∧ (n = m + k * N ∨ m = n + k * N ∨ m + n = k * N) := by
  rcases h with h | h
  · rcases le_total m n with hle | hle
    · obtain ⟨k, hk⟩ := (modEq_iff_exists_add_mul (N := N) hle).mp h
      refine ⟨k, ?_, Or.inl hk⟩
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · exfalso
        rw [hk0, Nat.zero_mul, Nat.add_zero] at hk
        exact hmn hk.symm
      · exact hkpos
    · obtain ⟨k, hk⟩ := (modEq_iff_exists_add_mul (N := N) hle).mp h.symm
      refine ⟨k, ?_, Or.inr (Or.inl hk)⟩
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · exfalso
        rw [hk0, Nat.zero_mul, Nat.add_zero] at hk
        exact hmn hk
      · exact hkpos
  · obtain ⟨k, hk⟩ := (sum_modEq_zero_iff_exists_mul (N := N)).mp h
    refine ⟨k, ?_, Or.inr (Or.inr hk)⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exfalso
      rw [hk0, Nat.zero_mul] at hk
      omega
    · exact hkpos

end BandCollapse