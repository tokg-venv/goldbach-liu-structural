import Counting4
import Mathlib

/-!
# Proposition 3.5: the converse of the decomposition, and disjointness

`Counting4.admissible_decomposition` shows every admissible pair lies in one
of the three families.  Here: every member of the plus or mirror family is
admissible, and the two families are disjoint for `N > 0` (both `k` are
positive, so `(k+k')N = 0` is impossible). -/

namespace BandCollapse

/-- **A member of the plus family is congruent to its partner.** -/
theorem admissible_of_plus {N m k : ℕ} : (m + k * N) ≡ m [MOD N] := by
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_right]

/-- **A member of the mirror family is congruent to its partner.** -/
theorem admissible_of_mirror {N n k : ℕ} : (n + k * N) ≡ n [MOD N] :=
  admissible_of_plus

/-- **The plus and mirror families are disjoint** for `N > 0`. -/
theorem plus_mirror_disjoint {N k k' m n : ℕ} (hN : 0 < N)
    (hk : 0 < k) (_hk' : 0 < k')
    (h1 : n = m + k * N) (h2 : m = n + k' * N) : False := by
  have h : k' * N + k * N = 0 := by omega
  have hk0 : k * N = 0 := by omega
  have : k = 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exact h0
    · have : 0 < k * N := Nat.mul_pos hpos hN
      omega
  omega

end BandCollapse