import QuadForm
import Paper
import Poisson

/-!
# The quantitative collapse: the constants `B_m` and the count `C`

Theorem 3.4 of the paper bounds the off-diagonal part of the quadratic form
by `C(N,Xi) * ||h||^2` with

    B_m = sum_{sigma in {alpha,beta}} m^(-2-2 sigma) / (2 (1+sigma)),
    C(N,Xi) = 2 pi sum_{(m,n) in P} Lambda(m) Lambda(n) sqrt(m n) sqrt(B_m B_n),

and `P` the set of admissible pairs.  This file defines `B_m`, the pair count
of Proposition 3.5, and proves the paper's `C = 0` case at the critical value.

The factor `1/(2(1+sigma))` in `B_m` is exactly the Poisson integral
`A_sigma(0)` divided by `2 pi`, which is `one_div_two_mul_eq_poisson` in
`Poisson.lean`. -/

open scoped BigOperators
open ArithmeticFunction

namespace BandCollapse

/-- The constant `B_m` of Theorem 3.4. -/
noncomputable def Bcoef (alpha beta : ℝ) (m : ℕ) : ℝ :=
  Real.rpow (m : ℝ) (-2 - 2 * alpha) / (2 * (1 + alpha))
    + Real.rpow (m : ℝ) (-2 - 2 * beta) / (2 * (1 + beta))

/-- **`B_m` expressed through the Poisson integral.**  Each `1/(2(1+sigma))`
factor is `A_sigma(0)/(2 pi)`. -/
theorem Bcoef_eq_poisson {alpha beta : ℝ} (ha : 0 < 1 + alpha) (hb : 0 < 1 + beta)
    (m : ℕ) :
    Bcoef alpha beta m
      = Real.rpow (m : ℝ) (-2 - 2 * alpha)
          * ((1 / (2 * Real.pi)) * ∫ t : ℝ, ((1 + alpha) ^ 2 + t ^ 2)⁻¹)
        + Real.rpow (m : ℝ) (-2 - 2 * beta)
          * ((1 / (2 * Real.pi)) * ∫ t : ℝ, ((1 + beta) ^ 2 + t ^ 2)⁻¹) := by
  unfold Bcoef
  rw [div_eq_mul_inv, div_eq_mul_inv,
    one_div_two_mul_eq_poisson ha, one_div_two_mul_eq_poisson hb]

/-- **Positivity of `B_m`** for positive `m` on both lines. -/
theorem Bcoef_pos {alpha beta : ℝ} (ha : 0 < 1 + alpha) (hb : 0 < 1 + beta)
    {m : ℕ} (hm : 1 ≤ m) : 0 < Bcoef alpha beta m := by
  unfold Bcoef
  have h1 : 0 < (2 : ℝ) * (1 + alpha) := by linarith
  have h2 : 0 < (2 : ℝ) * (1 + beta) := by linarith
  have hpos : 0 < Real.rpow (m : ℝ) (-2 - 2 * alpha) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast hm
  have hpos2 : 0 < Real.rpow (m : ℝ) (-2 - 2 * beta) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast hm
  have := div_pos hpos h1
  have := div_pos hpos2 h2
  linarith

/-- The number of admissible pairs of Proposition 3.5: `n = +- m (mod N)`,
`m != n`, both `<= X`, and `(mn, N) = 1`. -/
noncomputable def pairCount (N X : ℕ) : ℕ :=
  (((Finset.Icc 1 X).product (Finset.Icc 1 X)).filter
    (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ Nat.Coprime (p.1 * p.2) N ∧
      (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0))).card

/-- **The count vanishes at the critical value `2X <= N`.**  This is the
paper's statement that the number of admissible pairs is zero at `s = 0`,
now for the count itself rather than for a generic pair. -/
theorem pairCount_eq_zero {N X : ℕ} (hN : 0 < N) (h2X : 2 * X ≤ N) :
    pairCount N X = 0 := by
  unfold pairCount
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨m, n⟩ hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hprod, hmn, hcop, hmod⟩ := hp
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hprod
  rw [Finset.mem_Icc] at hm hn
  exact no_admissible_pair_of_two_mul_le hN h2X hm.1 hm.2 hn.1 hn.2 hmn hmod

/-! ## The weighted count `W_1` (Remark 3.5)

The paper bounds the collapse constant by `2 pi kappa^2 W_1` where `W_1` is
the `Lambda`-weighted count over the same admissible pairs.  Unlike the
ordinary count, which grows like `e^(2s)`, `W_1` grows only like `e^s`; the
crude bound `Lambda(n) <= log n` is what makes the weighted version
survivable and the unweighted one useless.  Both facts are recorded here:
the definition, and the vanishing at the critical value. -/

/-- The `Lambda`-weighted count of Remark 3.5. -/
noncomputable def weightedCount (N X : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.Icc 1 X).product (Finset.Icc 1 X)).filter
      (fun q : ℕ × ℕ => q.1 ≠ q.2 ∧ Nat.Coprime (q.1 * q.2) N ∧
        (q.2 ≡ q.1 [MOD N] ∨ (q.1 + q.2) % N = 0)),
    (vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ) / Real.sqrt ((p.1 : ℝ) * p.2)

/-- **The weighted count vanishes at the critical value**, as the unweighted
one does. -/
theorem weightedCount_eq_zero {N X : ℕ} (hN : 0 < N) (h2X : 2 * X ≤ N) :
    weightedCount N X = 0 := by
  unfold weightedCount
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hprod, hmn, hcop, hmod⟩ := hp
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hprod
  rw [Finset.mem_Icc] at hm hn
  exact absurd hmod (no_admissible_pair_of_two_mul_le hN h2X hm.1 hm.2 hn.1 hn.2 hmn)

/-- The crude bound `Lambda(n) <= log n` on which Remark 3.5 comments. -/
theorem vonMangoldt_le_log' {n : ℕ} : (vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
  vonMangoldt_le_log

end BandCollapse
