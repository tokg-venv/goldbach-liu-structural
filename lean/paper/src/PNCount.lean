import PNRank
import Mathlib

/-!
# Every Dirichlet character takes `-1` to `+1` or `-1`

`chi(-1)^2 = chi(1) = 1`, so `chi(-1)` is a square root of unity; over `Complex`
that means `+1` or `-1`.  This is what makes the odd/even distinction a dichotomy,
and it is the counting step behind Proposition 3.2's rank bound. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **`chi(-1)^2 = 1`.** -/
theorem neg_one_sq_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, show (-1 : ZMod N) * -1 = 1 by ring, map_one]

/-- **`chi(-1)` is `1` or `-1`.** -/
theorem neg_one_char_eq_one_or {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq := neg_one_sq_char χ
  have hfac : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · left; linear_combination h
  · right; linear_combination h


/-- **Even and odd exhaust the characters.**  `chi(-1) = 1` is exactly `not chi.Odd`.
-/
theorem even_iff_not_odd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ↔ ¬χ.Odd := by
  constructor
  · intro h hc
    rw [DirichletCharacter.Odd] at hc
    rw [h] at hc
    norm_num at hc
  · intro hc
    rcases neg_one_char_eq_one_or χ with h1 | h1
    · exact h1
    · exact absurd h1 hc


/-- Multiplication by an odd character swaps odd and even. -/
theorem odd_mul_iff_not_odd {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) (hψ : ψ.Odd) (χ : DirichletCharacter ℂ N) :
    (χ * ψ).Odd ↔ ¬χ.Odd := by
  have hneg : (χ * ψ) (-1) = χ (-1) * ψ (-1) := rfl
  have hψ' : ψ (-1) = -1 := hψ
  constructor
  · intro h hc
    rw [DirichletCharacter.Odd] at h
    rw [hneg, hψ'] at h
    rw [show χ (-1) = -1 from hc] at h
    norm_num at h
  · intro hc
    rw [DirichletCharacter.Odd, hneg, hψ']
    rcases neg_one_char_eq_one_or χ with h1 | h1
    · rw [h1]; norm_num
    · exact absurd h1 hc

/-- **The odd and even characters are equinumerous.** -/
theorem card_odd_eq_card_even {N : ℕ} [NeZero N]
    (h : ∃ ψ : DirichletCharacter ℂ N, ψ.Odd) :
    Fintype.card {χ : DirichletCharacter ℂ N // χ.Odd}
      = Fintype.card {χ : DirichletCharacter ℂ N // ¬χ.Odd} := by
  obtain ⟨ψ, hψ⟩ := h
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight ψ) ?_)
  intro χ
  constructor
  · intro hc hcon
    exact ((odd_mul_iff_not_odd ψ hψ χ).mp hcon) hc
  · intro hc
    by_contra hnot
    exact hc ((odd_mul_iff_not_odd ψ hψ χ).mpr hnot)

/-- **The odd characters number half of `phi(N)`.** -/
theorem two_mul_card_odd_eq_totient {N : ℕ} [NeZero N]
    (h : ∃ ψ : DirichletCharacter ℂ N, ψ.Odd) :
    2 * Fintype.card {χ : DirichletCharacter ℂ N // χ.Odd} = Nat.totient N := by
  have hhalf := card_odd_eq_card_even h
  have hle : Fintype.card {χ : DirichletCharacter ℂ N // χ.Odd}
      ≤ Fintype.card (DirichletCharacter ℂ N) := Fintype.card_subtype_le _
  have hcompl := Fintype.card_subtype_compl (fun χ : DirichletCharacter ℂ N => χ.Odd)
  have htot : Fintype.card (DirichletCharacter ℂ N) = Nat.totient N := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
  omega

end BandCollapse