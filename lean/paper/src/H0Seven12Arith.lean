import EulerProduct
import Mathlib

/-!
# Arithmetic side of (7.12): convergence and positivity of the twin prime constant

`Hexagon.lean` defines the twin prime constant as the infinite product

  C₂ = ∏_{p > 2} (1 - 1/(p-1)²)

and the Goldbach singular series `𝔖(N)`, but it deliberately does not prove that the
product converges; its positivity statements are stated conditionally on `0 < C₂`.

This module fills that gap: comparison with `4 Σ p⁻²` gives convergence of
`Σ_p (p-1)⁻²`, hence multipliability of the factors `1 - (p-1)⁻²` over the odd primes
(`Real.multipliable_one_add_of_summable`); the product is then identified with
`Real.exp` of a convergent log-sum, which yields `0 < C₂` unconditionally.  The
conditional positivity and lower bounds for `𝔖(N)` in `Hexagon`/`EulerProduct` then
become unconditional.

The Dirichlet series `S_N(w) = Σ_k 𝔖(kN) k^{-w}`, its Euler product, and the growth
bound (4.6) are developed in subsequent modules on top of `singularSeries`.
-/

namespace BandCollapse

open scoped Topology Finset

/-- The subtype of odd primes. -/
abbrev OddPrime : Type := {q : Nat.Primes // (q : ℕ) ≠ 2}

/-- The shifted inverse-square weight on primes, `p ↦ (p-1)⁻²`. -/
noncomputable def primeShiftSq (p : Nat.Primes) : ℝ := (((p : ℕ) : ℝ) - 1)⁻¹ ^ 2

/-- **Convergence of `Σ_p (p-1)⁻²`.**  Comparison with `4 p⁻²`, whose summability over the
primes is `Nat.Primes.summable_rpow`. -/
theorem summable_primeShiftSq : Summable primeShiftSq := by
  have hbase : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-2 : ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  have hmaj : Summable (fun p : Nat.Primes => (4 : ℝ) * (p : ℝ) ^ (-2 : ℝ)) :=
    hbase.mul_left 4
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hmaj
  · unfold primeShiftSq
    positivity
  · unfold primeShiftSq
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hle : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hsq : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle 2
    calc (((p : ℕ) : ℝ) - 1)⁻¹ ^ 2 = 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by
          rw [inv_pow, inv_eq_one_div]
      _ ≤ 1 / ((p : ℝ) / 2) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hsq
      _ = 4 * (p : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hp0.le, Real.rpow_two, ← inv_pow]
          field_simp
          ring

/-- Summability of `(p-1)⁻²` over the odd primes. -/
theorem summable_primeShiftSq_odd : Summable (fun p : OddPrime => primeShiftSq p) := by
  refine (summable_subtype_iff_indicator (s := {q : Nat.Primes | (q : ℕ) ≠ 2})
    (f := primeShiftSq)).mpr ?_
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) summable_primeShiftSq
  · by_cases hp : (p : ℕ) ≠ 2
    · rw [Set.indicator_of_mem hp]
      unfold primeShiftSq
      positivity
    · rw [Set.indicator_of_notMem hp]
  · by_cases hp : (p : ℕ) ≠ 2
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      unfold primeShiftSq
      positivity

/-- **Multipliability of the twin-prime factors over the odd primes.** -/
theorem multipliable_twinProduct :
    Multipliable (fun p : OddPrime => 1 - primeShiftSq p) := by
  have h : Multipliable (fun p : OddPrime => 1 + (-primeShiftSq p)) :=
    Real.multipliable_one_add_of_summable summable_primeShiftSq_odd.neg
  simpa [sub_eq_add_neg] using h

/-- Each twin-prime factor over an odd prime is positive (indeed `≥ 3/4`). -/
theorem twin_factor_pos (p : OddPrime) : 0 < 1 - primeShiftSq p := by
  have hne : ((p : Nat.Primes) : ℕ) ≠ 2 := p.property
  have hp2 : 2 ≤ ((p : Nat.Primes) : ℕ) := (p : Nat.Primes).prop.two_le
  have hp3 : 3 ≤ ((p : Nat.Primes) : ℕ) := by omega
  have hp3R : (3 : ℝ) ≤ (((p : Nat.Primes) : ℕ) : ℝ) := by exact_mod_cast hp3
  have h2R : (2 : ℝ) ≤ (((p : Nat.Primes) : ℕ) : ℝ) - 1 := by linarith
  have hinv : ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    have hx : (0 : ℝ) < (((p : Nat.Primes) : ℕ) : ℝ) - 1 := by linarith
    exact (inv_le_inv₀ hx (by norm_num)).mpr h2R
  have hsq : (((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹) ^ 2 ≤ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) hinv 2
    norm_num at h ⊢
    exact h
  unfold primeShiftSq
  linarith

/-- **The twin prime constant is positive.**  This discharges the hypothesis of
`singularSeries_pos` and `singularSeries_ge` in `Hexagon`/`EulerProduct`. -/
theorem twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  have hlog : Summable (fun p : OddPrime => Real.log (1 - primeShiftSq p)) := by
    have h := Real.summable_log_one_add_of_summable summable_primeShiftSq_odd.neg
    simpa [sub_eq_add_neg] using h
  have hprod : ∏' p : OddPrime, (1 - primeShiftSq p) = twinPrimeConstant := by
    unfold twinPrimeConstant
    rfl
  rw [← hprod, ← Real.rexp_tsum_eq_tprod twin_factor_pos hlog]
  exact Real.exp_pos _

/-- **Unconditional positivity of the singular series.** -/
theorem singularSeries_pos' {N : ℕ} : 0 < singularSeries N :=
  singularSeries_pos twinPrimeConstant_pos

/-- **Unconditional lower bound `𝔖(N) ≥ 2 C₂`.** -/
theorem singularSeries_ge' {N : ℕ} : 2 * twinPrimeConstant ≤ singularSeries N :=
  singularSeries_ge twinPrimeConstant_pos.le

end BandCollapse