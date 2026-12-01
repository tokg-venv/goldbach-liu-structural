import Mathlib

/-!
# Twin prime constant: convergence, positivity, and upper bound

Secondary candidate PR for `Mathlib/NumberTheory/TwinPrimeConstant.lean` (or an Euler-product /
prime-constants file).

## Main definitions and results

* `twinPrimeConstant`: `∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2}, (1 - ((p : ℝ) - 1)⁻¹ ^ 2)`.
* `multipliable_twinPrimeConstant`: the defining infinite product converges.
* `twinPrimeConstant_pos`: `0 < twinPrimeConstant`.
* `twinPrimeConstant_le_one`: `twinPrimeConstant ≤ 1`.
-/

open scoped Topology BigOperators

/-- The twin prime constant `C₂ = ∏_{p > 2} (1 - 1 / (p - 1)²)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2}, (1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2)

private lemma summable_prime_sub_one_inv_sq :
    Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) - 1)⁻¹ ^ 2) := by
  have hbase : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-2 : ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hbase.mul_left 4)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hsq : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc (((p : ℕ) : ℝ) - 1)⁻¹ ^ 2 = 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by
        rw [inv_pow, inv_eq_one_div]
    _ ≤ 1 / ((p : ℝ) / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
    _ = 4 * (p : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hp0.le, Real.rpow_two, ← inv_pow]
        field_simp
        ring

private lemma summable_oddPrime_sub_one_inv_sq :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} =>
      ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2) :=
  summable_prime_sub_one_inv_sq.comp_injective Subtype.val_injective

/-- Each factor of `twinPrimeConstant` is positive (in fact `≥ 3/4`). -/
lemma twinPrimeConstant_factor_pos (p : {p : Nat.Primes // (p : ℕ) ≠ 2}) :
    0 < 1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2 := by
  have hne : ((p : Nat.Primes) : ℕ) ≠ 2 := p.property
  have hp2 : 2 ≤ ((p : Nat.Primes) : ℕ) := (p : Nat.Primes).prop.two_le
  have hp3 : 3 ≤ ((p : Nat.Primes) : ℕ) := by omega
  have hp3R : (3 : ℝ) ≤ (((p : Nat.Primes) : ℕ) : ℝ) := by exact_mod_cast hp3
  have hpos : (0 : ℝ) < (((p : Nat.Primes) : ℕ) : ℝ) - 1 := by linarith
  have hinv : ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num)).mpr (by linarith)
  have hsq : ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2
    norm_num at h ⊢
    exact h
  linarith

/-- Each factor of `twinPrimeConstant` is at most `1`. -/
lemma twinPrimeConstant_factor_le_one (p : {p : Nat.Primes // (p : ℕ) ≠ 2}) :
    1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2 ≤ 1 := by
  have : (0 : ℝ) ≤ ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2 := by positivity
  linarith

/-- The infinite product defining `twinPrimeConstant` converges. -/
theorem multipliable_twinPrimeConstant :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} =>
      1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2) := by
  have h := Real.multipliable_one_add_of_summable summable_oddPrime_sub_one_inv_sq.neg
  simpa [sub_eq_add_neg] using h

/-- **Positivity of the twin prime constant:** `0 < C₂`. -/
theorem twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  have hlog : Summable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} =>
      Real.log (1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2)) := by
    have h := Real.summable_log_one_add_of_summable summable_oddPrime_sub_one_inv_sq.neg
    simpa [sub_eq_add_neg] using h
  unfold twinPrimeConstant
  rw [← Real.rexp_tsum_eq_tprod twinPrimeConstant_factor_pos hlog]
  exact Real.exp_pos _

/-- **Upper bound for the twin prime constant:** `C₂ ≤ 1`. -/
theorem twinPrimeConstant_le_one : twinPrimeConstant ≤ 1 := by
  have hprod : HasProd (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} =>
      1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2) twinPrimeConstant :=
    multipliable_twinPrimeConstant.hasProd
  refine le_of_tendsto hprod (Filter.Eventually.of_forall (fun F => ?_))
  induction F using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq]
    have h1 := twinPrimeConstant_factor_le_one q
    have h0 := (twinPrimeConstant_factor_pos q).le
    have hs0 : 0 ≤ ∏ p ∈ s, (1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2) :=
      Finset.prod_nonneg (fun p _ => (twinPrimeConstant_factor_pos p).le)
    nlinarith
