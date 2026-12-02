import Mathlib
import Lemma34EchiBound
import LogDerivEuler

/-!
# The bound for `(L'/L)(2,χ)` (residual estimate of Lemma 3.4)

For `Re s > 1`, `gchi N χ (s - 1/2) = -Σ Λ(n)χ(n)n^{-s}`.  At `s = 2` this gives
`(L'/L)(2,χ) = -Σ Λ(n)χ(n)n^{-2}`, hence
`‖(L'/L)(2,χ)‖ ≤ Σ Λ(n)/n² =: B`, an absolute constant (independent of χ and N).
The series converges since `Λ(n) ≤ log n ≤ 2√n`, so `Λ(n)/n² ≤ 2 n^{-3/2}`.
This discharges the `log_deriv_two_growth` field of `Lemma34Residual`.
-/

namespace BandCollapse

open scoped BigOperators
open ArithmeticFunction

theorem vonMangoldt_le_two_sqrt (n : ℕ) :
    (vonMangoldt n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hp : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [Real.log_sqrt (le_of_lt hp)]
        ring
      have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    exact le_trans vonMangoldt_le_log hlog

theorem vonMangoldt_div_sq_le (n : ℕ) :
    (vonMangoldt n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_le_iff₀ (by positivity)]
    have h1 : (vonMangoldt n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := vonMangoldt_le_two_sqrt n
    have h2 : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have h3 : (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (x := (n : ℝ)) (n := 2), ← Real.rpow_add hp]
      norm_num
    calc (vonMangoldt n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := h1
      _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [h2]
      _ = 2 * ((n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ 2) := by rw [h3]
      _ = 2 * (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ 2 := by ring

theorem summable_vonMangoldt_div_sq :
    Summable (fun n : ℕ => (vonMangoldt n : ℝ) / (n : ℝ) ^ 2) := by
  have hg : Summable (fun n : ℕ => 2 * (n : ℝ) ^ (-3 / 2 : ℝ)) := by
    have h := (Real.summable_nat_rpow (p := (-3 / 2 : ℝ))).mpr (by norm_num)
    exact h.mul_left 2
  exact hg.of_nonneg_of_le (fun n => by positivity) (fun n => vonMangoldt_div_sq_le n)

theorem logDeriv_two_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
      ≤ ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := by
  have hw : (1 / 2 : ℝ) < (3 / 2 : ℂ).re := by norm_num
  have htsum := gchi_eq_neg_tsum (N := N) χ (w := (3 / 2 : ℂ)) hw
  have hgchi : gchi N χ (3 / 2) = logDeriv (fun x => DirichletCharacter.LFunction χ x) 2 := by
    unfold gchi
    norm_num
  have hs : Summable (fun n : ℕ =>
      (vonMangoldt n : ℂ) * (χ (n : ZMod N)) / (n : ℂ) ^ (1 / 2 + (3 / 2 : ℂ))) := by
    have h0 := summable_vonMangoldt_mul_chi (N := N) χ (s := (2 : ℂ)) (by norm_num)
    convert h0 using 1 with n
    norm_num
  have hnorm_summable : Summable (fun n : ℕ =>
      ‖(vonMangoldt n : ℂ) * (χ (n : ZMod N)) / (n : ℂ) ^ (1 / 2 + (3 / 2 : ℂ))‖) :=
    hs.norm
  have hnorm_le : ∀ n : ℕ,
      ‖(vonMangoldt n : ℂ) * (χ (n : ZMod N)) / (n : ℂ) ^ (1 / 2 + (3 / 2 : ℂ))‖
        ≤ (vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnorm : ‖(n : ℂ) ^ (1 / 2 + (3 / 2 : ℂ))‖ = (n : ℝ) ^ 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
        norm_num
      have hchi : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have hnum : ‖(vonMangoldt n : ℂ)‖ = (vonMangoldt n : ℝ) := by
        rw [show (vonMangoldt n : ℂ) = ((vonMangoldt n : ℝ) : ℂ) by simp]
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (vonMangoldt n : ℝ))]
      rw [norm_div, norm_mul, hnorm, hnum]
      have h2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hle : (vonMangoldt n : ℝ) * ‖χ (n : ZMod N)‖ ≤ (vonMangoldt n : ℝ) := by
        rw [mul_comm]
        exact mul_le_of_le_one_left (by positivity) hchi
      exact (div_le_div_iff₀ h2 h2).mpr
        (mul_le_mul_of_nonneg_right hle (le_of_lt h2))
  calc ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
      = ‖gchi N χ (3 / 2)‖ := by rw [hgchi]
    _ = ‖∑' n : ℕ, (vonMangoldt n : ℂ) * (χ (n : ZMod N)) /
          (n : ℂ) ^ (1 / 2 + (3 / 2 : ℂ))‖ := by rw [htsum, norm_neg]
    _ ≤ ∑' n : ℕ, ‖(vonMangoldt n : ℂ) * (χ (n : ZMod N)) /
          (n : ℂ) ^ (1 / 2 + (3 / 2 : ℂ))‖ := norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ 2 :=
        hnorm_summable.tsum_le_tsum hnorm_le summable_vonMangoldt_div_sq

theorem log_deriv_two_growth_holds {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
        ≤ C * Real.log ((N : ℝ) + 2) := by
  set B : ℝ := ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ 2 with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact tsum_nonneg (fun n => by positivity)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlogpos : 0 < Real.log ((N : ℝ) + 2) := by
    refine Real.log_pos ?_
    linarith
  refine ⟨B / Real.log ((N : ℝ) + 2), div_nonneg hB0 hlogpos.le, ?_⟩
  rw [div_mul_cancel₀ B (ne_of_gt hlogpos)]
  exact logDeriv_two_bound χ

end BandCollapse