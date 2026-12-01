import Mathlib

/-!
# Odd-character orthogonality

The identity that converts the quadratic form of `P_N` into a sum over the
two congruence classes `n = +- m (mod N)`:

    (1 / phi(N)) * sum over chi of (1 - chi (-1)) * chi(b^-1) * chi(a)
      = [b = a] - [b = -a],

valid for `b` a unit modulo `N`.  The projector `1 - chi (-1)` equals `2` on
odd characters and `0` on even ones, so the sum runs effectively over the odd
characters only.  This is Li--Liu's orthogonality lemma, the first step in
the proof of the band-limited collapse (their Theorem 3.1 / our Theorem 3.1).
-/

open Finset

namespace BandCollapse

/-- The projector `1 - chi (-1)` equals `2` on odd characters. -/
lemma one_sub_apply_neg_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.Odd) : 1 - χ (-1) = 2 := by
  rw [DirichletCharacter.Odd] at hχ
  rw [hχ]
  ring

/-- The projector `1 - chi (-1)` vanishes on even characters. -/
lemma one_sub_apply_neg_one_of_not_odd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : ¬ χ.Odd) : 1 - χ (-1) = 0 := by
  have hsq : (χ (-1)) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq]
    simp
  have hne : χ (-1) ≠ -1 := fun h => hχ (by rw [DirichletCharacter.Odd]; exact h)
  have h1 : χ (-1) = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · exact absurd h hne
  rw [h1]
  ring

/-- **Odd-character orthogonality.**  Averaging `chi a * conj (chi b)` with the
odd-character projector over all characters modulo `N` gives the difference of
the two congruence indicators. -/
theorem odd_orthogonality {N : ℕ} [NeZero N] (a b : ZMod N) (hb : IsUnit b) :
    (1 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ b⁻¹ * χ a)
      = (if b = a then (1 : ℂ) else 0) - (if b = -a then (1 : ℂ) else 0) := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    have hpos : 0 < N.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    exact_mod_cast hpos.ne'
  have hsplit : ∀ χ : DirichletCharacter ℂ N,
      (1 - χ (-1)) * (χ b⁻¹ * χ a) = χ b⁻¹ * χ a - χ b⁻¹ * χ (-a) := by
    intro χ
    have hneg : χ (-1) * χ a = χ (-a) := by
      rw [← map_mul, neg_one_mul]
    calc (1 - χ (-1)) * (χ b⁻¹ * χ a)
        = χ b⁻¹ * χ a - χ (-1) * (χ b⁻¹ * χ a) := by ring
      _ = χ b⁻¹ * χ a - χ b⁻¹ * (χ (-1) * χ a) := by ring
      _ = χ b⁻¹ * χ a - χ b⁻¹ * χ (-a) := by rw [hneg]
  have h1 : ∑ χ : DirichletCharacter ℂ N, χ b⁻¹ * χ a
      = if b = a then (N.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := N) (a := b) hb a
  have h2 : ∑ χ : DirichletCharacter ℂ N, χ b⁻¹ * χ (-a)
      = if b = -a then (N.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := N) (a := b) hb (-a)
  have hsum : ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ b⁻¹ * χ a)
      = (if b = a then (N.totient : ℂ) else 0)
        - (if b = -a then (N.totient : ℂ) else 0) := by
    rw [Finset.sum_congr rfl (fun χ _ => hsplit χ), Finset.sum_sub_distrib, h1, h2]
  rw [hsum]
  by_cases hba : b = a
  · by_cases hbna : b = -a
    · simp only [ite_eq_left hba, ite_eq_left hbna]
      ring
    · simp only [ite_eq_left hba, ite_eq_right hbna, sub_zero, one_div]
      exact inv_mul_cancel₀ hφ
  · by_cases hbna : b = -a
    · simp only [ite_eq_right hba, ite_eq_left hbna, zero_sub, one_div]
      rw [mul_neg, inv_mul_cancel₀ hφ]
    · simp only [ite_eq_right hba, ite_eq_right hbna]
      ring

end BandCollapse
