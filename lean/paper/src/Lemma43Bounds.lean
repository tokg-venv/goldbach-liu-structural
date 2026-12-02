import Lemma43Residue
import Mathlib

/-!
# Lemma 4.3, the bounds (4.7)

The paper states `C₂ N/φ(N) ≤ S(N) ≪ (N/φ(N)) log log N`, and its proof of the
upper bound goes through Mertens' product theorem.  That route is unavailable in
Mathlib (there is no Mertens estimate), and it is also far from sharp.

This module proves both bounds **without** Mertens, using only the exact Euler
factor identity

  `(1 - (p-1)⁻²) (1 + 1/(p(p-2))) = 1`

already proved in `EulerFactor43.lean`.  Writing `D` for the odd prime divisors
of `N`, `a_p = 1 - (p-1)⁻²` and `b_p = 1 + 1/(p(p-2)) = a_p⁻¹`, the identity
`(p-1)/(p-2) = p/(p-1) · b_p` gives

  `S(N) = 2 C₂ ∏_{p ∈ D} (p-1)/(p-2) = 2 C₂ (∏_{p ∈ D} p/(p-1)) / ∏_{p ∈ D} a_p`.

Since `C₂ = (∏_{p ∈ D} a_p) · (∏_{p ∉ D} a_p)` and the second factor is `≤ 1`
(all `a_p ∈ (0,1]`), we get `∏_{p ∈ D} a_p ≥ C₂`, hence

  `S(N) ≤ 2 ∏_{p ∈ D} p/(p-1) ≤ 2 N/φ(N)`,

and for even `N`, where `N/φ(N) = 2 ∏_{p ∈ D} p/(p-1)`, the sharper

  `S(N) ≤ N/φ(N)`.

The lower bound `C₂ N/φ(N) ≤ S(N)` follows from `(p-1)/(p-2) ≥ p/(p-1)` and
`N/φ(N) ≤ 2 ∏_{p ∈ D} p/(p-1)`.

So the true size of `S(N)` is `≍ N/φ(N)`, and the `log log N` in (4.7) is an
artefact of the paper's cruder route.  Nothing here depends on Lemma 3.4 or GRH.

**Implementation note.**  This Mathlib snapshot does not register
`IsOrderedMonoid ℝ` / `MulLeftMono ℝ`, so `Finset.prod_le_prod` and
`tprod_le_one` are unavailable for real-valued products.  Product comparisons
are therefore done by hand (`prod_le_prod_real_odd`), and the infinite-product
comparison `C₂ ≤ ∏_{p ∈ D} a_p` goes through the additive group: split
`∑' log a_p` with `Summable.sum_add_tsum_compl`, use that the complementary sum
is `≤ 0`, and exponentiate.
-/

open scoped BigOperators

namespace BandCollapse

/-! ## A product comparison for real-valued products -/

/-- `∏ f ≤ ∏ g` for nonnegative `f`, proved by induction (avoids the
`MulLeftMono ℝ` instance that this Mathlib snapshot does not provide). -/
lemma prod_le_prod_real_odd {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans hfa (h a (Finset.mem_insert_self a s))
      exact mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => h i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))) hga

/-! ## Pointwise comparisons -/

/-- For `p > 2`, `p/(p-1) ≤ (p-1)/(p-2)`. -/
lemma ratio_le_eulerFactor {p : ℝ} (hp : 2 < p) :
    p / (p - 1) ≤ (p - 1) / (p - 2) := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hp2 : (0 : ℝ) < p - 2 := by linarith
  rw [div_le_div_iff₀ hp1 hp2]
  nlinarith

/-- For an odd prime, `2 < p` as a real inequality. -/
lemma two_lt_coe_odd (p : OddPrime) : (2 : ℝ) < ((p : ℕ) : ℝ) := by
  have h2 : 2 ≤ (p : ℕ) := (p.1.2).two_le
  have hne : (p : ℕ) ≠ 2 := p.2
  have hlt : 2 < (p : ℕ) := lt_of_le_of_ne h2 (Ne.symm hne)
  exact_mod_cast hlt

/-- `2 < p` for an odd prime, as a natural-number inequality. -/
lemma two_lt_nat_odd (p : OddPrime) : 2 < (p : ℕ) := by
  have h2 : 2 ≤ (p : ℕ) := (p.1.2).two_le
  have hne : (p : ℕ) ≠ 2 := p.2
  exact lt_of_le_of_ne h2 (Ne.symm hne)

/-- `1 ≤ (p-1)/(p-2)` for odd primes. -/
lemma one_le_eulerFactor_odd (p : OddPrime) :
    (1 : ℝ) ≤ ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2) :=
  one_le_eulerFactor (p := (p : ℕ)) p.1.2 p.2

/-- For odd primes, `p/(p-1) ≤ (p-1)/(p-2)`. -/
lemma ratio_le_eulerFactor_odd (p : OddPrime) :
    (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1)
      ≤ ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2) :=
  ratio_le_eulerFactor (two_lt_coe_odd p)

/-! ## Products over the odd prime divisors -/

/-- The `b`-factors multiply to the inverse of the `a`-factors. -/
lemma prod_a_mul_prod_b {N : ℕ} :
    (∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p))
      * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ))) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun p _ => ?_)
  have hp2 : (2 : ℝ) < ((p : ℕ) : ℝ) := two_lt_coe_odd p
  simpa [bFactor, primeShiftSq] using eulerFactor_identity hp2

/-- `∏_{p ∈ D} b_p = (∏_{p ∈ D} a_p)⁻¹`. -/
lemma prod_bFactor_eq_inv {N : ℕ} :
    (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)))
      = (∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p))⁻¹ :=
  eq_inv_of_mul_eq_one_right (prod_a_mul_prod_b (N := N))

/-- **`C₂` is dominated by the finite product over the odd prime divisors.**

Proved on the additive side: `C₂ = exp (∑' log a_p)`, the finite product is
`exp (∑_{p ∈ D} log a_p)`, and the complementary sum is `≤ 0` since every
`log a_p ≤ 0`. -/
lemma twinPrimeConstant_le_prod_a {N : ℕ} :
    twinPrimeConstant ≤ ∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p) := by
  have hlog : Summable (fun p : OddPrime => Real.log (1 - primeShiftSq p)) :=
    log_summable_odd
  have hsplit := hlog.sum_add_tsum_compl (s := oddPrimeDivisors N)
  have hcompl : (∑' c : ↥((oddPrimeDivisors N : Set OddPrime)ᶜ),
      Real.log (1 - primeShiftSq c.1)) ≤ 0 := by
    refine tsum_nonpos (fun c => ?_)
    refine Real.log_nonpos (a_pos c.1).le ?_
    have hnn : 0 ≤ primeShiftSq c.1 := by
      unfold primeShiftSq
      positivity
    linarith
  have hexpC : twinPrimeConstant = Real.exp (∑' p : OddPrime,
      Real.log (1 - primeShiftSq p)) :=
    (@Real.rexp_tsum_eq_tprod OddPrime
      (fun p => 1 - primeShiftSq p) (fun p => a_pos p) hlog).symm
  have hexpA : (∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p))
      = Real.exp (∑ p ∈ oddPrimeDivisors N, Real.log (1 - primeShiftSq p)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _ => (Real.exp_log (a_pos p)).symm)
  rw [hexpC, hexpA]
  refine Real.exp_le_exp.mpr ?_
  linarith [hsplit]

/-- Positivity of the finite `a`-product. -/
lemma prod_a_pos {N : ℕ} :
    0 < ∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p) :=
  lt_of_lt_of_le twinPrimeConstant_pos (twinPrimeConstant_le_prod_a (N := N))

/-- Positivity of the finite `b`-product. -/
lemma prod_b_pos {N : ℕ} :
    0 < ∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)) := by
  refine Finset.prod_pos (fun p _ => ?_)
  exact bFactor_pos (two_lt_nat_odd p)

/-- Nonnegativity of a product of `p/(p-1)` over a set of prime divisors. -/
lemma prod_ratio_nonneg {N : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, p ∈ N.primeFactors) :
    0 ≤ ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) := by
  refine Finset.prod_nonneg (fun p hp => ?_)
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs p hp)).two_le
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith
  have h1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  exact div_nonneg hp0 h1

/-- `∏_{p ∈ D} p/(p-1) ≤ N/φ(N)`. -/
lemma prod_ratio_le_totient_ratio {N : ℕ} (hN : 0 < N) :
    (∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
      ≤ (N : ℝ) / Nat.totient N := by
  rw [prod_oddPrimeDivisors_eq (fun p => ((p : ℝ) / ((p : ℝ) - 1))), totient_ratio hN]
  by_cases h2 : 2 ∈ N.primeFactors
  · rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h2]
    have hD : N.primeFactors \ {2} = N.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter]
    rw [hD]
    have hnn : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2),
        ((p : ℝ) / ((p : ℝ) - 1)) :=
      prod_ratio_nonneg (fun p hp => (Finset.mem_filter.mp hp).1)
    have h1f : (1 : ℝ) ≤ (((2 : ℕ)) : ℝ) / ((((2 : ℕ)) : ℝ) - 1) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right h1f hnn]
  · have hD : N.primeFactors.filter (fun p => p ≠ 2) = N.primeFactors := by
      refine Finset.filter_true_of_mem (fun p hp => ?_)
      rintro rfl
      exact h2 hp
    rw [hD]

/-- `N/φ(N) ≤ 2 ∏_{p ∈ D} p/(p-1)`. -/
lemma totient_ratio_le_two_prod_ratio {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / Nat.totient N
      ≤ 2 * ∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1) := by
  rw [prod_oddPrimeDivisors_eq (fun p => ((p : ℝ) / ((p : ℝ) - 1))), totient_ratio hN]
  by_cases h2 : 2 ∈ N.primeFactors
  · rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h2]
    have hD : N.primeFactors \ {2} = N.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter]
    rw [hD]
    have hnn : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2),
        ((p : ℝ) / ((p : ℝ) - 1)) :=
      prod_ratio_nonneg (fun p hp => (Finset.mem_filter.mp hp).1)
    have h1f : (1 : ℝ) ≤ (((2 : ℕ)) : ℝ) / ((((2 : ℕ)) : ℝ) - 1) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right h1f hnn]
  · have hD : N.primeFactors.filter (fun p => p ≠ 2) = N.primeFactors := by
      refine Finset.filter_true_of_mem (fun p hp => ?_)
      rintro rfl
      exact h2 hp
    rw [hD]
    have hnn : 0 ≤ ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
      prod_ratio_nonneg (fun p hp => hp)
    linarith

/-! ## The two bounds of (4.7) -/

/-- **Upper bound, key step:** `S(N) ≤ 2 ∏_{p | N, p odd} p/(p-1)`.

This is where `C₂` cancels: `S(N) = 2 C₂ (∏ p/(p-1)) / ∏ a_p` and `∏ a_p ≥ C₂`. -/
theorem singularSeries_le_two_prod_ratio {N : ℕ} (hN : 0 < N) :
    singularSeries N
      ≤ 2 * ∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1) := by
  have hS : singularSeries N = 2 * twinPrimeConstant *
      ∏ p ∈ oddPrimeDivisors N, ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2) :=
    singularSeries_eq_prod_oddPrimeDivisors hN
  have hQeq : (∏ p ∈ oddPrimeDivisors N,
        ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2))
      = (∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
        * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have hp2 : (2 : ℝ) < ((p : ℕ) : ℝ) := two_lt_coe_odd p
    have h := eulerFactor_ratio hp2
    simp only [bFactor]
    linarith [h]
  have hB : 0 ≤ ∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)) := (prod_b_pos (N := N)).le
  have hC2A : twinPrimeConstant ≤ ∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p) :=
    twinPrimeConstant_le_prod_a (N := N)
  have hstep : twinPrimeConstant * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)))
      ≤ (∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p))
        * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ))) :=
    mul_le_mul_of_nonneg_right hC2A hB
  have hAB : (∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p))
      * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ))) = 1 := prod_a_mul_prod_b (N := N)
  have hRnn : 0 ≤ 2 * ∏ p ∈ oddPrimeDivisors N,
      (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1) := by
    rw [prod_oddPrimeDivisors_eq (fun p => ((p : ℝ) / ((p : ℝ) - 1)))]
    have h := prod_ratio_nonneg (N := N)
      (s := N.primeFactors.filter (fun p => p ≠ 2))
      (fun p hp => (Finset.mem_filter.mp hp).1)
    linarith
  calc singularSeries N
      = 2 * twinPrimeConstant *
          ((∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
            * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)))) := by rw [hS, hQeq]
    _ = 2 * (∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
          * (twinPrimeConstant * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)))) := by ring
    _ ≤ 2 * (∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
          * ((∏ p ∈ oddPrimeDivisors N, (1 - primeShiftSq p))
            * (∏ p ∈ oddPrimeDivisors N, bFactor ((p : ℕ)))) :=
        mul_le_mul_of_nonneg_left hstep hRnn
    _ = 2 * ∏ p ∈ oddPrimeDivisors N, (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1) := by
        rw [hAB, mul_one]

/-- **(4.7), upper bound** (stronger than the paper): `S(N) ≤ 2 N/φ(N)`. -/
theorem singularSeries_le_two_mul {N : ℕ} (hN : 0 < N) :
    singularSeries N ≤ 2 * ((N : ℝ) / Nat.totient N) := by
  have h1 := singularSeries_le_two_prod_ratio hN
  have h2 := prod_ratio_le_totient_ratio hN
  linarith

/-- **(4.7), upper bound for even `N`:** `S(N) ≤ N/φ(N)`. -/
theorem singularSeries_le_even {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N) :
    singularSeries N ≤ (N : ℝ) / Nat.totient N := by
  have h1 := singularSeries_le_two_prod_ratio hN
  have h2 : (2 : ℝ) * ∏ p ∈ oddPrimeDivisors N,
      (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1) = (N : ℝ) / Nat.totient N := by
    rw [totient_ratio_even hN heven, prod_oddPrimeDivisors_eq
      (fun p => ((p : ℝ) / ((p : ℝ) - 1)))]
  linarith

/-- **(4.7), lower bound:** `C₂ N/φ(N) ≤ S(N)`. -/
theorem singularSeries_ge_const_mul {N : ℕ} (hN : 0 < N) :
    twinPrimeConstant * ((N : ℝ) / Nat.totient N) ≤ singularSeries N := by
  have hQge : (∏ p ∈ oddPrimeDivisors N,
        (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
      ≤ ∏ p ∈ oddPrimeDivisors N,
        ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2) := by
    refine prod_le_prod_real_odd _ (fun p _ => ?_) (fun p _ => ratio_le_eulerFactor_odd p)
    have hp2 : (2 : ℝ) < ((p : ℕ) : ℝ) := two_lt_coe_odd p
    have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := by linarith
    exact div_nonneg hp0 (by linarith)
  have h2 := totient_ratio_le_two_prod_ratio hN
  have hCpos : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have h2' : twinPrimeConstant * ((N : ℝ) / Nat.totient N)
      ≤ twinPrimeConstant * (2 * ∏ p ∈ oddPrimeDivisors N,
          (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left h2 hCpos.le
  have h3 : 2 * twinPrimeConstant * (∏ p ∈ oddPrimeDivisors N,
        (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1))
      ≤ 2 * twinPrimeConstant * (∏ p ∈ oddPrimeDivisors N,
        ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2)) := by
    have hnn : 0 ≤ 2 * twinPrimeConstant := by linarith
    exact mul_le_mul_of_nonneg_left hQge hnn
  calc twinPrimeConstant * ((N : ℝ) / Nat.totient N)
      ≤ twinPrimeConstant * (2 * ∏ p ∈ oddPrimeDivisors N,
          (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1)) := h2'
    _ = 2 * twinPrimeConstant * ∏ p ∈ oddPrimeDivisors N,
          (((p : ℕ)) : ℝ) / ((((p : ℕ)) : ℝ) - 1) := by ring
    _ ≤ 2 * twinPrimeConstant * ∏ p ∈ oddPrimeDivisors N,
          ((((p : ℕ)) : ℝ) - 1) / ((((p : ℕ)) : ℝ) - 2) := h3
    _ = singularSeries N := by rw [singularSeries_eq_prod_oddPrimeDivisors hN]

/-- The paper's literal (4.7) upper bound, as a corollary of the sharper bound. -/
theorem singularSeries_le_loglog {N : ℕ} (hN : 0 < N)
    (hlog : 2 ≤ Real.log (Real.log (N : ℝ))) :
    singularSeries N ≤ ((N : ℝ) / Nat.totient N) * Real.log (Real.log (N : ℝ)) := by
  have h1 : singularSeries N ≤ 2 * ((N : ℝ) / Nat.totient N) := singularSeries_le_two_mul hN
  have hφ : (0 : ℝ) < Nat.totient N := by exact_mod_cast Nat.totient_pos.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 ≤ (N : ℝ) / Nat.totient N := (div_pos hNpos hφ).le
  have h2 : 2 * ((N : ℝ) / Nat.totient N)
      ≤ ((N : ℝ) / Nat.totient N) * Real.log (Real.log (N : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog hq
    linarith
  linarith

end BandCollapse
