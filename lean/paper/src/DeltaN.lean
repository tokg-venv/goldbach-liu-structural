import H0Seven12Arith
import Certified
import Mathlib

/-!
# The threshold `delta_N` of Hypothesis (R), and the certified violations

`Certified.lean` proves Theorem 7.1 from two numerical inputs per `N`: a lower
bound `qlo <= ||T_N||` and an upper bound `delta <= dhi` for `delta_N`.  The
second is *not* an arbitrary real number: it is

  `delta_N = sqrt (S(N) / N) * (log N) ^ (3/2)`,

with `S(N)` the Goldbach singular series.  This module defines `deltaN` and
proves the three upper bounds used by the certificates, so that each
certificate now has a single numerical hypothesis (the lower bound for
`||T_N||`) instead of two.

## What is proved, and what is not

The numerical content is of two kinds.

* The logarithmic bounds `log 90014 < 11.41`, `log 90026 < 11.41`,
  `log 40022 < 10.6` are proved here from `Real.exp_one_gt_d9` and the
  Taylor lower bound `sum_le_exp_of_nonneg`.  No external input.
* The bound on the twin prime constant `C_2 <= 0.6628` is proved from the
  definition: `C_2 = exp (sum_p log (1 - (p-1)^(-2)))`, the sum is at most
  its finite part over the odd primes `<= 47`, and that finite product is
  `0.66278...`, computed by `norm_num`.  No external input.

What is *not* formalized is the numerical production of the lower bounds
`qlo <= ||T_N||` (sieves, quadrature, interval arithmetic); that is stated as
a hypothesis in `Certified.lean` and is unchanged here.

The resulting bounds are deliberately coarser than the paper's printed
intervals (`deltaN 90014 < 0.16` rather than `< 0.147566...`), which is what
makes them provable without high-precision numerics.  They are still strong
enough to be disjoint from the corresponding lower bounds for `||T_N||`.
-/

open scoped BigOperators

namespace BandCollapse

/-! ## The twin prime constant is at most `0.6628` -/

/-- The odd primes up to `47`, as a list. -/
def primesUpTo47 : List OddPrime :=
  [⟨⟨3, by norm_num⟩, by norm_num⟩, ⟨⟨5, by norm_num⟩, by norm_num⟩,
   ⟨⟨7, by norm_num⟩, by norm_num⟩, ⟨⟨11, by norm_num⟩, by norm_num⟩,
   ⟨⟨13, by norm_num⟩, by norm_num⟩, ⟨⟨17, by norm_num⟩, by norm_num⟩,
   ⟨⟨19, by norm_num⟩, by norm_num⟩, ⟨⟨23, by norm_num⟩, by norm_num⟩,
   ⟨⟨29, by norm_num⟩, by norm_num⟩, ⟨⟨31, by norm_num⟩, by norm_num⟩,
   ⟨⟨37, by norm_num⟩, by norm_num⟩, ⟨⟨41, by norm_num⟩, by norm_num⟩,
   ⟨⟨43, by norm_num⟩, by norm_num⟩, ⟨⟨47, by norm_num⟩, by norm_num⟩]

lemma primesUpTo47_nodup : primesUpTo47.Nodup := by decide

/-- **A numerical upper bound for the twin prime constant.**

`C_2 = exp (sum_p log (1 - (p-1)^(-2)))`.  Every logarithm is `<= 0`, so the
sum is at most its finite part over the odd primes up to `47`; exponentiating
turns that finite sum into the finite product, which `norm_num` evaluates to
`0.662782... < 0.6628`. -/
theorem twinPrimeConstant_le_6628 : twinPrimeConstant ≤ 0.6628 := by
  have hlog : Summable (fun p : OddPrime => Real.log (1 - primeShiftSq p)) := by
    have h := Real.summable_log_one_add_of_summable summable_primeShiftSq_odd.neg
    simpa [sub_eq_add_neg] using h
  have hprod : (∏' p : OddPrime, (1 - primeShiftSq p)) = twinPrimeConstant := by
    unfold twinPrimeConstant
    rfl
  have hexp : twinPrimeConstant
      = Real.exp (∑' p : OddPrime, Real.log (1 - primeShiftSq p)) := by
    rw [← hprod, ← Real.rexp_tsum_eq_tprod twin_factor_pos hlog]
  have hsplit := hlog.sum_add_tsum_compl (s := primesUpTo47.toFinset)
  have hcompl : (∑' p : ↥((primesUpTo47.toFinset : Set OddPrime)ᶜ),
      Real.log (1 - primeShiftSq p.1)) ≤ 0 := by
    refine tsum_nonpos (fun p => ?_)
    refine Real.log_nonpos (twin_factor_pos p.1).le ?_
    have h1 : 0 ≤ primeShiftSq p.1 := by
      unfold primeShiftSq; positivity
    linarith
  have hsum : (∑' p : OddPrime, Real.log (1 - primeShiftSq p))
      ≤ ∑ p ∈ primesUpTo47.toFinset, Real.log (1 - primeShiftSq p) := by
    linarith
  calc twinPrimeConstant
      = Real.exp (∑' p : OddPrime, Real.log (1 - primeShiftSq p)) := hexp
    _ ≤ Real.exp (∑ p ∈ primesUpTo47.toFinset, Real.log (1 - primeShiftSq p)) :=
        Real.exp_le_exp.mpr hsum
    _ = ∏ p ∈ primesUpTo47.toFinset, (1 - primeShiftSq p) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl (fun p _ => Real.exp_log (twin_factor_pos p))
    _ ≤ 0.6628 := by
        rw [List.prod_toFinset _ primesUpTo47_nodup]
        norm_num [primesUpTo47, primeShiftSq]

/-! ## The singular series at `N = 2p` -/

/-- For an odd prime `p`, the odd prime divisors of `2p` are exactly `{p}`. -/
theorem primeFactors_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((2 * p).primeFactors.filter (fun q => q ≠ 2)) = {p} := by
  ext q
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hq, hdvd, -⟩, hq2⟩
    have hq' : Nat.Prime q := hq
    rcases hq'.dvd_mul.mp hdvd with h | h
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq' Nat.prime_two).mp h
      exact absurd hqeq hq2
    · exact (Nat.prime_dvd_prime_iff_eq hq' hp).mp h
  · rintro rfl
    exact ⟨⟨hp, ⟨2, by ring⟩, by have h := hp.two_le; omega⟩, hp2⟩

/-- **The singular series at `N = 2p`:** `S(2p) = 2 C_2 (p-1)/(p-2)`. -/
theorem singularSeries_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    singularSeries (2 * p)
      = 2 * twinPrimeConstant * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  unfold singularSeries
  rw [primeFactors_two_mul_prime hp hp2, Finset.prod_singleton]

/-! ## The definition of `delta_N` -/

/-- **The threshold of Hypothesis (R):**
`delta_N = sqrt (S(N)/N) * (log N)^(3/2)`. -/
noncomputable def deltaN (N : ℕ) : ℝ :=
  Real.sqrt (singularSeries N / N) * (Real.log N) ^ (3 / 2 : ℝ)

/-! ## Logarithmic bounds

Each is proved from `exp 1 > 2.7182818283` and the four-term Taylor bound for
`exp` on a small remainder, e.g. `exp 11.41 = exp 11 * exp 0.41` with
`exp 11 = (exp 1)^11 > 2.7182818283^11` and
`exp 0.41 > 1 + 0.41 + 0.41^2/2 + 0.41^3/6 + 0.41^4/24`. -/

/-- `log 90014 < 11.41`. -/
theorem log_90014_lt : Real.log 90014 < 11.41 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h11 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ h11 (by norm_num) (by norm_num)
  have hexp11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
    simpa using Real.exp_nat_mul (x := (1 : ℝ)) (n := 11)
  have htail : (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24 : ℝ)
      ≤ Real.exp 0.41 := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.41 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    exact h
  have hsplit : Real.exp 11.41 = Real.exp 11 * Real.exp 0.41 := by
    rw [show (11.41 : ℝ) = 11 + 0.41 by norm_num, Real.exp_add]
  rw [hsplit, hexp11]
  calc (90014 : ℝ)
      < (2.7182818283 : ℝ) ^ 11 *
          (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24) := by norm_num
    _ < (Real.exp 1) ^ 11 * Real.exp 0.41 := by
        calc (2.7182818283 : ℝ) ^ 11 *
              (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24)
            < (Real.exp 1) ^ 11 *
              (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24) :=
              mul_lt_mul_of_pos_right hpow (by norm_num)
          _ ≤ (Real.exp 1) ^ 11 * Real.exp 0.41 :=
              mul_le_mul_of_nonneg_left htail (by positivity)

/-- `log 90026 < 11.41`. -/
theorem log_90026_lt : Real.log 90026 < 11.41 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h11 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ h11 (by norm_num) (by norm_num)
  have hexp11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
    simpa using Real.exp_nat_mul (x := (1 : ℝ)) (n := 11)
  have htail : (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24 : ℝ)
      ≤ Real.exp 0.41 := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.41 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    exact h
  have hsplit : Real.exp 11.41 = Real.exp 11 * Real.exp 0.41 := by
    rw [show (11.41 : ℝ) = 11 + 0.41 by norm_num, Real.exp_add]
  rw [hsplit, hexp11]
  calc (90026 : ℝ)
      < (2.7182818283 : ℝ) ^ 11 *
          (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24) := by norm_num
    _ < (Real.exp 1) ^ 11 * Real.exp 0.41 := by
        calc (2.7182818283 : ℝ) ^ 11 *
              (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24)
            < (Real.exp 1) ^ 11 *
              (1 + 0.41 + 0.41 ^ 2 / 2 + 0.41 ^ 3 / 6 + 0.41 ^ 4 / 24) :=
              mul_lt_mul_of_pos_right hpow (by norm_num)
          _ ≤ (Real.exp 1) ^ 11 * Real.exp 0.41 :=
              mul_le_mul_of_nonneg_left htail (by positivity)

/-- `log 40022 < 10.6`. -/
theorem log_40022_lt : Real.log 40022 < 10.6 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h11 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
    pow_lt_pow_left₀ h11 (by norm_num) (by norm_num)
  have hexp10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
    simpa using Real.exp_nat_mul (x := (1 : ℝ)) (n := 10)
  have htail : (1 + 0.6 + 0.6 ^ 2 / 2 + 0.6 ^ 3 / 6 + 0.6 ^ 4 / 24 : ℝ) ≤ Real.exp 0.6 := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.6 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    exact h
  have hsplit : Real.exp 10.6 = Real.exp 10 * Real.exp 0.6 := by
    rw [show (10.6 : ℝ) = 10 + 0.6 by norm_num, Real.exp_add]
  rw [hsplit, hexp10]
  calc (40022 : ℝ)
      < (2.7182818283 : ℝ) ^ 10 *
          (1 + 0.6 + 0.6 ^ 2 / 2 + 0.6 ^ 3 / 6 + 0.6 ^ 4 / 24) := by norm_num
    _ < (Real.exp 1) ^ 10 * Real.exp 0.6 := by
        calc (2.7182818283 : ℝ) ^ 10 *
              (1 + 0.6 + 0.6 ^ 2 / 2 + 0.6 ^ 3 / 6 + 0.6 ^ 4 / 24)
            < (Real.exp 1) ^ 10 *
              (1 + 0.6 + 0.6 ^ 2 / 2 + 0.6 ^ 3 / 6 + 0.6 ^ 4 / 24) :=
              mul_lt_mul_of_pos_right hpow (by norm_num)
          _ ≤ (Real.exp 1) ^ 10 * Real.exp 0.6 :=
              mul_le_mul_of_nonneg_left htail (by positivity)

/-! ## Upper bounds for `S(N)` at the three certified moduli -/

/-- `S(90014) <= 1.326`. -/
theorem singularSeries_90014_le : singularSeries 90014 ≤ 1.326 := by
  have h := singularSeries_two_mul_prime (by norm_num : Nat.Prime 45007) (by norm_num)
  have h90014 : (2 : ℕ) * 45007 = 90014 := by norm_num
  rw [h90014] at h
  rw [h]
  have hC := twinPrimeConstant_le_6628
  have hCpos := twinPrimeConstant_pos
  nlinarith

/-- `S(90026) <= 1.326`. -/
theorem singularSeries_90026_le : singularSeries 90026 ≤ 1.326 := by
  have h := singularSeries_two_mul_prime (by norm_num : Nat.Prime 45013) (by norm_num)
  have h90026 : (2 : ℕ) * 45013 = 90026 := by norm_num
  rw [h90026] at h
  rw [h]
  have hC := twinPrimeConstant_le_6628
  have hCpos := twinPrimeConstant_pos
  nlinarith

/-- `S(40022) <= 1.326`. -/
theorem singularSeries_40022_le : singularSeries 40022 ≤ 1.326 := by
  have h := singularSeries_two_mul_prime (by norm_num : Nat.Prime 20011) (by norm_num)
  have h40022 : (2 : ℕ) * 20011 = 40022 := by norm_num
  rw [h40022] at h
  rw [h]
  have hC := twinPrimeConstant_le_6628
  have hCpos := twinPrimeConstant_pos
  nlinarith

/-! ## The three `delta_N` bounds -/

/-- `delta_N` at `N = 90014` is below `0.16`. -/
theorem deltaN_90014_lt : deltaN 90014 < 0.16 := by
  unfold deltaN
  have hS := singularSeries_90014_le
  have hlog := log_90014_lt
  have hlogpos : 0 < Real.log 90014 := Real.log_pos (by norm_num)
  have hsqrt : Real.sqrt (singularSeries 90014 / 90014) ≤ Real.sqrt (1.326 / 90014) := by
    refine Real.sqrt_le_sqrt ?_
    gcongr
  have hsqrt2 : Real.sqrt (1.326 / 90014) < 0.00384 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrpow : (Real.log 90014) ^ (3 / 2 : ℝ) < 38.59 := by
    rw [Real.rpow_div_two_eq_sqrt 3 hlogpos.le]
    have hs : Real.sqrt (Real.log 90014) < 3.379 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    calc Real.sqrt (Real.log 90014) ^ (3 : ℝ) < (3.379 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_lt_rpow (Real.sqrt_nonneg _) hs (by norm_num)
      _ < 38.59 := by norm_num [Real.rpow_natCast]
  calc Real.sqrt (singularSeries 90014 / 90014) * (Real.log 90014) ^ (3 / 2 : ℝ)
      ≤ Real.sqrt (1.326 / 90014) * 38.59 :=
        mul_le_mul hsqrt hrpow.le (by positivity) (by positivity)
    _ < 0.16 := by
        calc Real.sqrt (1.326 / 90014) * 38.59 < 0.00384 * 38.59 :=
              mul_lt_mul_of_pos_right hsqrt2 (by norm_num)
          _ < 0.16 := by norm_num

/-- `delta_N` at `N = 90026` is below `0.16`. -/
theorem deltaN_90026_lt : deltaN 90026 < 0.16 := by
  unfold deltaN
  have hS := singularSeries_90026_le
  have hlog := log_90026_lt
  have hlogpos : 0 < Real.log 90026 := Real.log_pos (by norm_num)
  have hsqrt : Real.sqrt (singularSeries 90026 / 90026) ≤ Real.sqrt (1.326 / 90026) := by
    refine Real.sqrt_le_sqrt ?_
    gcongr
  have hsqrt2 : Real.sqrt (1.326 / 90026) < 0.00384 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrpow : (Real.log 90026) ^ (3 / 2 : ℝ) < 38.59 := by
    rw [Real.rpow_div_two_eq_sqrt 3 hlogpos.le]
    have hs : Real.sqrt (Real.log 90026) < 3.379 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    calc Real.sqrt (Real.log 90026) ^ (3 : ℝ) < (3.379 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_lt_rpow (Real.sqrt_nonneg _) hs (by norm_num)
      _ < 38.59 := by norm_num [Real.rpow_natCast]
  calc Real.sqrt (singularSeries 90026 / 90026) * (Real.log 90026) ^ (3 / 2 : ℝ)
      ≤ Real.sqrt (1.326 / 90026) * 38.59 :=
        mul_le_mul hsqrt hrpow.le (by positivity) (by positivity)
    _ < 0.16 := by
        calc Real.sqrt (1.326 / 90026) * 38.59 < 0.00384 * 38.59 :=
              mul_lt_mul_of_pos_right hsqrt2 (by norm_num)
          _ < 0.16 := by norm_num

/-- `delta_N` at `N = 40022` is below `0.19879`. -/
theorem deltaN_40022_lt : deltaN 40022 < 0.19879 := by
  unfold deltaN
  have hS := singularSeries_40022_le
  have hlog := log_40022_lt
  have hlogpos : 0 < Real.log 40022 := Real.log_pos (by norm_num)
  have hsqrt : Real.sqrt (singularSeries 40022 / 40022) ≤ Real.sqrt (1.326 / 40022) := by
    refine Real.sqrt_le_sqrt ?_
    gcongr
  have hsqrt2 : Real.sqrt (1.326 / 40022) < 0.005757 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrpow : (Real.log 40022) ^ (3 / 2 : ℝ) < 34.52 := by
    rw [Real.rpow_div_two_eq_sqrt 3 hlogpos.le]
    have hs : Real.sqrt (Real.log 40022) < 3.256 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    calc Real.sqrt (Real.log 40022) ^ (3 : ℝ) < (3.256 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_lt_rpow (Real.sqrt_nonneg _) hs (by norm_num)
      _ < 34.52 := by norm_num [Real.rpow_natCast]
  calc Real.sqrt (singularSeries 40022 / 40022) * (Real.log 40022) ^ (3 / 2 : ℝ)
      ≤ Real.sqrt (1.326 / 40022) * 34.52 :=
        mul_le_mul hsqrt hrpow.le (by positivity) (by positivity)
    _ < 0.19879 := by
        calc Real.sqrt (1.326 / 40022) * 34.52 < 0.005757 * 34.52 :=
              mul_lt_mul_of_pos_right hsqrt2 (by norm_num)
          _ < 0.19879 := by norm_num

/-! ## Theorem 7.1 with `delta_N` discharged

The originals in `Certified.lean` take `delta` as an arbitrary real with an
upper bound printed in the paper.  These versions replace that bound by the
definition of `deltaN` and the proved numerical inequalities above, leaving
only the lower bound for `||T_N||` as a numerical hypothesis. -/

/-- **Theorem 7.1 at `N = 90014`, with `delta_N` discharged.** -/
theorem certified_90014_deltaN {normT delta : ℝ}
    (hq : (0.195586911273 : ℝ) ≤ normT)
    (hd : delta ≤ deltaN 90014)
    (hδ : 0 < delta) :
    ¬ IsR (normT / delta) := by
  have hd' : delta ≤ 0.16 := le_of_lt (lt_of_le_of_lt hd deltaN_90014_lt)
  exact not_IsR_of_interval_certificate hq hd' (by norm_num) hδ

/-- **Theorem 7.1 at `N = 90026`, with `delta_N` discharged.** -/
theorem certified_90026_deltaN {normT delta : ℝ}
    (hq : (0.168100323250 : ℝ) ≤ normT)
    (hd : delta ≤ deltaN 90026)
    (hδ : 0 < delta) :
    ¬ IsR (normT / delta) := by
  have hd' : delta ≤ 0.16 := le_of_lt (lt_of_le_of_lt hd deltaN_90026_lt)
  exact not_IsR_of_interval_certificate hq hd' (by norm_num) hδ

/-- **Theorem 7.1 at `N = 40022`, with `delta_N` discharged.**  This is the
tightest of the three: the margin is `0.198799... - 0.198146...`, about
`0.33%`, and our crude bound `deltaN 40022 < 0.19879` still fits inside it. -/
theorem certified_40022_deltaN {normT delta : ℝ}
    (hq : (0.198799361728 : ℝ) ≤ normT)
    (hd : delta ≤ deltaN 40022)
    (hδ : 0 < delta) :
    ¬ IsR (normT / delta) := by
  have hd' : delta ≤ 0.19879 := le_of_lt (lt_of_le_of_lt hd deltaN_40022_lt)
  exact not_IsR_of_interval_certificate hq hd' (by norm_num) hδ

end BandCollapse
