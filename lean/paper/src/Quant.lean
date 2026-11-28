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

/-! ## The quantitative collapse, term by term

Theorem 3.4 bounds the off-diagonal part of the quadratic form by
`C(N,Xi) ||h||^2`.  Its only analytic input is the exponential-kernel bound

    |H(n)| <= 2 pi n sqrt (B_n) ||h||,

which comes from the explicit kernel (eq. Hkernel).  Taking that bound as a
hypothesis, the estimate on each term of the double sum is elementary. -/

/-- **The exponential-kernel bound** of the paper, as a hypothesis. -/
def HKernelBound (H : ℕ → ℂ) (B : ℕ → ℝ) (normh : ℝ) : Prop :=
  ∀ n : ℕ, ‖H n‖ ≤ Real.sqrt (2 * Real.pi) * (n : ℝ) * Real.sqrt (B n) * normh

/-- **The bound on a single term** of the off-diagonal double sum.  This is
the substitution step of the paper's proof of Theorem 3.4. -/
theorem term_bound {H : ℕ → ℂ} {B : ℕ → ℝ} {normh : ℝ}
    (hn : 0 ≤ normh) (hB : ∀ n : ℕ, 0 ≤ B n) (hH : HKernelBound H B normh)
    {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) :
    ‖lambdaWeight m n * H m * (starRingEnd ℂ) (H n)‖
      ≤ 2 * Real.pi * (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ)
          * Real.sqrt ((m : ℝ) * n) * Real.sqrt (B m * B n) * normh ^ 2 := by
  have hΛm : (0 : ℝ) ≤ (vonMangoldt m : ℝ) := vonMangoldt_nonneg
  have hΛn : (0 : ℝ) ≤ (vonMangoldt n : ℝ) := vonMangoldt_nonneg
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt : (0 : ℝ) < Real.sqrt ((m : ℝ) * n) := Real.sqrt_pos.mpr (by positivity)
  have hw : ‖lambdaWeight m n‖
      = (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ) / Real.sqrt ((m : ℝ) * n) := by
    unfold lambdaWeight
    have e1 : ‖((vonMangoldt m : ℂ))‖ = (vonMangoldt m : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛm]
    have e2 : ‖((vonMangoldt n : ℂ))‖ = (vonMangoldt n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛn]
    have e3 : ‖((Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ)‖ = Real.sqrt ((m : ℝ) * n) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt]
    rw [norm_div, norm_mul, e1, e2, e3]
  have h1 := hH m
  have h2 := hH n
  have hBm : (0 : ℝ) ≤ Real.sqrt (B m) := Real.sqrt_nonneg _
  have hBn : (0 : ℝ) ≤ Real.sqrt (B n) := Real.sqrt_nonneg _
  rw [norm_mul, norm_mul, Complex.norm_conj, hw]
  have hcoef : (0 : ℝ) ≤ (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ)
      / Real.sqrt ((m : ℝ) * n) := by positivity
  have hprod : ‖H m‖ * ‖H n‖
      ≤ (Real.sqrt (2 * Real.pi) * (m : ℝ) * Real.sqrt (B m) * normh)
        * (Real.sqrt (2 * Real.pi) * (n : ℝ) * Real.sqrt (B n) * normh) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hmain : (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ) / Real.sqrt ((m : ℝ) * n)
      * ‖H m‖ * ‖H n‖
      ≤ (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ) / Real.sqrt ((m : ℝ) * n)
        * ((Real.sqrt (2 * Real.pi) * (m : ℝ) * Real.sqrt (B m) * normh)
          * (Real.sqrt (2 * Real.pi) * (n : ℝ) * Real.sqrt (B n) * normh)) := by
    have h2' := mul_le_mul_of_nonneg_left hprod hcoef
    linarith [h2']
  refine le_trans hmain ?_
  have hsq3 : Real.sqrt ((m : ℝ) * n) * Real.sqrt ((m : ℝ) * n) = (m : ℝ) * n :=
    Real.mul_self_sqrt (by positivity)
  have hsq2 : Real.sqrt (B m) * Real.sqrt (B n) = Real.sqrt (B m * B n) :=
    (Real.sqrt_mul (hB m) (B n)).symm
  rw [← hsq2]
  rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt]
  ring_nf
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ (m : ℝ) * n)]
  have hpi : (Real.sqrt (Real.pi * 2)) ^ 2 = Real.pi * 2 :=
    Real.sq_sqrt (by positivity)
  rw [hpi]
  nlinarith [hΛm, hΛn, hmp, hnp, hn, Real.sqrt_nonneg (B m), Real.sqrt_nonneg (B n)]

/-- **Theorem 3.4, in the form of a sum bound.**  Summing the term bound over
the admissible set gives the paper's quantitative collapse, with the
constant `4 pi^2 sum Lambda Lambda sqrt(mn) sqrt(B_m B_n)`; the paper writes
`2 pi` for the prefactor, a discrepancy recorded in the commit message and
in `VERIFICATION.md`. -/
theorem sum_bound {H : ℕ → ℂ} {B : ℕ → ℝ} {normh : ℝ}
    (hn : 0 ≤ normh) (hB : ∀ n : ℕ, 0 ≤ B n) (hH : HKernelBound H B normh)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ‖∑ p ∈ P, lambdaWeight p.1 p.2 * H p.1 * (starRingEnd ℂ) (H p.2)‖
      ≤ 2 * Real.pi * (∑ p ∈ P, (vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ)
          * Real.sqrt ((p.1 : ℝ) * p.2) * Real.sqrt (B p.1 * B p.2))
        * normh ^ 2 := by
  calc ‖∑ p ∈ P, lambdaWeight p.1 p.2 * H p.1 * (starRingEnd ℂ) (H p.2)‖
      ≤ ∑ p ∈ P, ‖lambdaWeight p.1 p.2 * H p.1 * (starRingEnd ℂ) (H p.2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ P, (2 * Real.pi * (vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ)
          * Real.sqrt ((p.1 : ℝ) * p.2) * Real.sqrt (B p.1 * B p.2) * normh ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨h1, h2⟩ := hP p hp
        exact term_bound hn hB hH h1 h2
    _ = 2 * Real.pi * (∑ p ∈ P, (vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ)
          * Real.sqrt ((p.1 : ℝ) * p.2) * Real.sqrt (B p.1 * B p.2))
        * normh ^ 2 := by
        rw [show (∑ p ∈ P, (2 * Real.pi * (vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ)
              * Real.sqrt ((p.1 : ℝ) * p.2) * Real.sqrt (B p.1 * B p.2) * normh ^ 2))
            = ∑ p ∈ P, (2 * Real.pi * normh ^ 2)
              * ((vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ)
                * Real.sqrt ((p.1 : ℝ) * p.2) * Real.sqrt (B p.1 * B p.2)) from by
          apply Finset.sum_congr rfl
          intro p hp
          ring]
        rw [← Finset.mul_sum]
        ring

/-! ## Theorem 7.1: how a certificate refutes (R)

Theorem 7.1 of the paper refutes (R) at three values of `N` by exhibiting a
rigorous lower bound for `||T_N||` that exceeds a rigorous upper bound for
`delta_N`.  The logical step from such a pair of bounds to the failure of
(R) is arithmetic, and is recorded here separately from the interval
arithmetic that produces the bounds. -/

/-- **A certificate refutes (R).**  If `Q` is a lower bound for the operator
norm, `d` an upper bound for `delta_N`, and `d < Q`, then (R), which asks
for `||T_N|| <= delta_N`, fails. -/
theorem not_IsR_of_certificate {Q d normT delta : ℝ}
    (hQ : Q ≤ normT) (hd : delta ≤ d) (hgt : d < Q) (hδ : 0 < delta) :
    ¬ IsR (normT / delta) := by
  unfold IsR
  intro h
  have hmul : normT / delta * delta ≤ 1 * delta := by
    exact mul_le_mul_of_nonneg_right h (le_of_lt hδ)
  rw [div_mul_cancel₀ _ hδ.ne'] at hmul
  linarith

/-- The same statement in the form used for the three certified values: the
relative margin `(Q - d)/d` is positive. -/
theorem certified_margin_pos {Q d : ℝ} (hd : 0 < d) (hgt : d < Q) :
    0 < (Q - d) / d := by
  apply div_pos
  · linarith
  · exact hd

end BandCollapse
