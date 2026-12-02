import Lemma34Hyp
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# The `e_χ` bound (residual estimate of Lemma 3.4)

For `Re u > 1/2`,
  ‖e_χ(u)‖ ≤ log N / (√2 − 1),
because `‖χ*(p)‖ ≤ 1`, `‖p^u‖ = p^{Re u} > √2`, and `Σ_{p|N} log p ≤ log N`.
This discharges the `echi_growth` field of `Lemma34Residual`.
-/

namespace BandCollapse

open scoped BigOperators

theorem sum_log_primeFactors_le {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hprod_dvd : (∏ p ∈ N.primeFactors, p) ∣ N := Nat.prod_primeFactors_dvd N
  have hprod_pos : 0 < (∏ p ∈ N.primeFactors, p : ℕ) := by
    refine Finset.prod_pos (fun p hp => ?_)
    exact Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp)
  have h1 : (∏ p ∈ N.primeFactors, p : ℕ) ≤ N := Nat.le_of_dvd hN hprod_dvd
  have h1' : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hprod_pos' : 0 < ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast hprod_pos
  have hprod_eq : (∏ p ∈ N.primeFactors, (p : ℝ)) = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) :=
    by push_cast; rfl
  have hprod_pos'' : 0 < (∏ p ∈ N.primeFactors, (p : ℝ)) := by
    rw [hprod_eq]; exact hprod_pos'
  calc ∑ p ∈ N.primeFactors, Real.log (p : ℝ)
      = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp)).ne'
    _ = Real.log ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by rw [hprod_eq]
    _ ≤ Real.log (N : ℝ) := Real.log_le_log hprod_pos' h1'

theorem norm_cpow_sub_char_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {u : ℂ} (hu : (1 / 2 : ℝ) < u.re) {p : ℕ} (hp : p.Prime) :
    Real.sqrt 2 - 1 ≤ ‖(p : ℂ) ^ u - χ.primitiveCharacter (p : ZMod χ.conductor)‖ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hnorm : ‖(p : ℂ) ^ u‖ = (p : ℝ) ^ u.re := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  have hsqrt2 : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hgt : Real.sqrt 2 ≤ (p : ℝ) ^ u.re := by
    rw [hsqrt2]
    have hbase : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
    have hmono : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ u.re :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (p : ℝ)) (le_of_lt hu)
    linarith
  have hchi : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one _ _
  have h := norm_sub_norm_le ((p : ℂ) ^ u) (χ.primitiveCharacter (p : ZMod χ.conductor))
  rw [hnorm] at h
  linarith

theorem norm_echi_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {u : ℂ}
    (hu : (1 / 2 : ℝ) < u.re) :
    ‖echi χ u‖ ≤ Real.log (N : ℝ) / (Real.sqrt 2 - 1) := by
  have hpos : (0 : ℝ) < Real.sqrt 2 - 1 := by
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
      simpa using this
    linarith
  have hsum_log := sum_log_primeFactors_le (N := N) (NeZero.pos N)
  have hlog_nonneg : ∀ p ∈ N.primeFactors, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hterm : ∀ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor),
      ‖(χ.primitiveCharacter (p : ZMod χ.conductor)) * (Real.log p : ℂ) /
        ((p : ℂ) ^ u - χ.primitiveCharacter (p : ZMod χ.conductor))‖
        ≤ Real.log (p : ℝ) / (Real.sqrt 2 - 1) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hden := norm_cpow_sub_char_ge χ hu hpP
    have hlogp : (0 : ℝ) ≤ Real.log (p : ℝ) := hlog_nonneg p hp.1
    have hnum : ‖(χ.primitiveCharacter (p : ZMod χ.conductor)) * (Real.log p : ℂ)‖
        ≤ Real.log (p : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp]
      exact mul_le_of_le_one_left hlogp (DirichletCharacter.norm_le_one _ _)
    have hden_pos : (0 : ℝ) < ‖(p : ℂ) ^ u - χ.primitiveCharacter (p : ZMod χ.conductor)‖ :=
      lt_of_lt_of_le hpos hden
    rw [norm_div]
    rw [div_le_div_iff₀ hden_pos hpos]
    exact mul_le_mul hnum hden hpos.le hlogp
  have hsum_ineq : ∑ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor),
      Real.log (p : ℝ) ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro p hp _
    exact hlog_nonneg p hp
  calc ‖echi χ u‖
      ≤ ∑ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor),
          ‖(χ.primitiveCharacter (p : ZMod χ.conductor)) * (Real.log p : ℂ) /
            ((p : ℂ) ^ u - χ.primitiveCharacter (p : ZMod χ.conductor))‖ := by
        rw [echi]
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor),
          Real.log (p : ℝ) / (Real.sqrt 2 - 1) := Finset.sum_le_sum hterm
    _ = (∑ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor), Real.log (p : ℝ))
          / (Real.sqrt 2 - 1) := by rw [Finset.sum_div]
    _ ≤ (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) / (Real.sqrt 2 - 1) :=
        div_le_div_of_nonneg_right hsum_ineq hpos.le
    _ ≤ Real.log (N : ℝ) / (Real.sqrt 2 - 1) :=
        div_le_div_of_nonneg_right hsum_log hpos.le

end BandCollapse