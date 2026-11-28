import Paper
import Mathlib

/-!
# Proposition 3.5: the arithmetic of the family decomposition

In the super-linear regime the admissible pairs are no longer the graph of
`m |-> N - m`; they split into families indexed by `k`, according to whether
`n - m = kN`, `m - n = kN` or `m + n = kN`.  Each family is a line in the
square `[1,X]^2`, so it carries `X - kN + 1` or `kN - 1` lattice points;
that is the geometry behind the count in Proposition 3.5.

The asymptotic `C(Xi,N) = (3/8) phi(N) e^(2s) (1 + O(e^-s))` itself is not
proved here: it needs a count of coprime lattice points on those lines with
an error term.  What is proved is the congruence-to-shift equivalence on
which the decomposition rests. -/

namespace BandCollapse

/-- **A congruence, ordered, is a shift by a multiple of `N`.**  For `m ≤ n`,
`n ≡ m (mod N)` is the same as `n = m + kN`.  This is the arithmetic form of
the plus-class families of Proposition 3.5. -/
theorem modEq_iff_exists_add_mul {N m n : ℕ} (hmn : m ≤ n) :
    n ≡ m [MOD N] ↔ ∃ k : ℕ, n = m + k * N := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.symm.dvd'
    refine ⟨k, ?_⟩
    rw [← Nat.add_sub_of_le hmn, hk, mul_comm]
  · rintro ⟨k, rfl⟩
    rw [Nat.ModEq]
    simp [Nat.add_mul_mod_self_left]

/-- **The minus class is a multiple of `N`.**  `m + n ≡ 0 (mod N)` is the same
as `m + n = kN`; these are the minus-class families. -/
theorem sum_modEq_zero_iff_exists_mul {N m n : ℕ} :
    (m + n) % N = 0 ↔ ∃ k : ℕ, m + n = k * N := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨k, hk⟩
    rw [hk, mul_comm]
    exact Nat.mul_mod_right N k

end BandCollapse
