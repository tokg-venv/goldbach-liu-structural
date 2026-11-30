import PNFactor
import Dirichlet3
import LogBound
import HalfPlane
import Mathlib

/-!
# The logarithmic derivative of a factor of `P_N`, bounded

The bound that makes the logarithm series of `P_N` differentiable on `Re w > 0`.  On a
half-plane `Re y ≥ c > 0` put `ρ_p := p^(-c)/(p-2) < 1`; then `|z_p(y)| ≤ ρ_p` and

  |(log (1 + z_p))' y| = |z_p(y)| log p / |1 + z_p(y)| ≤ ρ_p / (1 - ρ_p) · log p,

uniformly in `y`.  These bounds are summable: for `p ≥ 5` one has `ρ_p ≤ 1/3`, which gives
`(3/2) ρ_p log p ≤ (9/2) log p p^(-(1+c))`, and the single prime `p = 3` is carried by
`exceptionalFactorConst c` times the summable weight `p^(-(2+c))`. -/

open MeasureTheory

namespace BandCollapse

/-- The constant that absorbs the single prime `3` into a summable majorant for the derivative bound. -/
noncomputable def exceptionalFactorConst (c : ℝ) : ℝ :=
  (3 : ℝ) ^ (2 + c) * (((3 : ℝ) ^ (-c)) / (1 - (3 : ℝ) ^ (-c))) * Real.log 3

theorem rho_three_lt_one {c : ℝ} (hc : 0 < c) : (3 : ℝ) ^ (-c) < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (show (-c : ℝ) < 0 by linarith)
  rw [Real.rpow_zero] at h
  exact h

theorem exceptionalFactorConst_nonneg {c : ℝ} (hc : 0 < c) : (0 : ℝ) ≤ exceptionalFactorConst c := by
  unfold exceptionalFactorConst
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (-c) := by positivity
  have h2 : (0 : ℝ) < 1 - (3 : ℝ) ^ (-c) := by linarith [rho_three_lt_one hc]
  exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg h1.le h2.le)) (by positivity)

/-- The bound `ρ_p/(1-ρ_p) · log p` by a fixed multiple of `log p · p^(-(1+c))`, except at `p = 3`,
where the exception is carried by `exceptionalFactorConst c · p^(-(2+c))`. -/
theorem PNprod_deriv_bound_le {p : ℕ} (hp : p = 3 ∨ 5 ≤ p) {c : ℝ} (hc : 0 < c) :
    ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ)
      ≤ (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c))) + exceptionalFactorConst c * (p : ℝ) ^ (-(2 + c)) := by
  rcases hp with rfl | hp5
  · push_cast
    have hρlt := rho_three_lt_one hc
    have hρpos : (0 : ℝ) < (3 : ℝ) ^ (-c) := by positivity
    have hKC : exceptionalFactorConst c * (3 : ℝ) ^ (-(2 + c)) = ((3 : ℝ) ^ (-c) / (1 - (3 : ℝ) ^ (-c))) * Real.log 3 := by
      rw [exceptionalFactorConst]
      have hcancel : (3 : ℝ) ^ (2 + c) * (3 : ℝ) ^ (-(2 + c)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        simp
      field_simp
      exact hcancel
    rw [show ((3 : ℝ) - 2) = 1 by norm_num, div_one, hKC]
    have hnn : (0 : ℝ) ≤ (9 / 2) * (Real.log 3 * (3 : ℝ) ^ (-(1 + c))) := by positivity
    linarith
  · have hρ := PNprod_rho_le_third_of_five hp5 hc
    have hlogpos : (0 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by
          have h : (1 : ℕ) ≤ p := by omega
          exact_mod_cast h)
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hpR : (0 : ℝ) < (p : ℝ) := by linarith
    have hρpos : (0 : ℝ) ≤ (p : ℝ) ^ (-c) / ((p : ℝ) - 2) :=
      div_nonneg (Real.rpow_nonneg hpR.le _) (by linarith)
    have h1ρ : (0 : ℝ) < 1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2) := by linarith
    have hinvle : 1 / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)) ≤ 3 / 2 := by
      rw [div_le_iff₀ h1ρ]
      linarith
    have hprod : (0 : ℝ) ≤ ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) :=
      mul_nonneg hρpos hlogpos
    have hsplit : (p : ℝ) ^ (-c) / ((p : ℝ) - 2) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)) *
          Real.log (p : ℝ)
        = ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) *
            (1 / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) := by ring
    rw [hsplit]
    calc ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) *
            (1 / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)))
        ≤ ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hinvle hprod
      _ = (3 / 2) * (Real.log (p : ℝ) * ((p : ℝ) ^ (-c) / ((p : ℝ) - 2))) := by ring
      _ ≤ (3 / 2) * (Real.log (p : ℝ) * (3 * (p : ℝ) ^ (-(1 + c)))) := by
          have hb : (p : ℝ) ^ (-c) / ((p : ℝ) - 2) ≤ 3 * (p : ℝ) ^ (-(1 + c)) := by
            have h3p : (3 : ℕ) ≤ p := by omega
            exact PNprod_term_le_three_mul h3p hc
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hlogpos) (by norm_num)
      _ = (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c))) := by ring
      _ ≤ (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c))) +
            exceptionalFactorConst c * (p : ℝ) ^ (-(2 + c)) := by
          have : (0 : ℝ) ≤ exceptionalFactorConst c * (p : ℝ) ^ (-(2 + c)) :=
            mul_nonneg (exceptionalFactorConst_nonneg hc) (by positivity)
          linarith

/-- **The derivative of the logarithm of a factor, bounded uniformly on `Re y ≥ c`.** -/
theorem norm_deriv_log_PNprod_factor_le {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {y : ℂ} {c : ℝ} (hc : c ≤ y.re) (hc0 : 0 < c) :
    ‖-((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2)) /
        (1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))‖
      ≤ (((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) * Real.log (p : ℝ) := by
  have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
  have hp3 : (3 : ℕ) ≤ (p : ℕ) := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hgt2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : (1 : ℕ) ≤ (p : ℕ) := by omega
    exact_mod_cast this
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hlogC : Complex.log ((p : ℝ) : ℂ) = (Real.log (p : ℝ) : ℂ) :=
    (Complex.ofReal_log hpR.le).symm
  have hlogpos : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  set ρ : ℝ := (p : ℝ) ^ (-c) / ((p : ℝ) - 2) with hρdef
  have hpowc : (p : ℝ) ^ (-y.re) ≤ (p : ℝ) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hzle : ‖(p : ℂ) ^ (-y) / ((p : ℂ) - 2)‖ ≤ ρ := by
    rw [norm_PNprod_term_eq hgt2 y]
    exact div_le_div_of_nonneg_right hpowc (by linarith)
  have hρlt : ρ < 1 := PNprod_rho_lt_one hp3 hc0
  have hρpos : (0 : ℝ) < ρ := by
    rw [hρdef]
    exact div_pos (Real.rpow_pos_of_pos hpR _) (by linarith)
  have hinv : ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖ ≤ (1 - ρ)⁻¹ := by
    have hlow : 1 - ρ ≤ ‖1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((p : ℂ) ^ (-y) / ((p : ℂ) - 2)))
      simp only [norm_neg, norm_one, sub_neg_eq_add] at h
      linarith
    rw [norm_inv]
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by linarith) hlow
  have h1 : ‖-((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2))‖
      = Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) := by
    rw [norm_neg, norm_div, norm_mul, hlogC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogpos]
    have hpow : ‖(p : ℂ) ^ (-y)‖ = (p : ℝ) ^ (-y.re) := by
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
      simp
    have hdenn : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
      rw [hcast]
      have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hpow, hdenn]
    ring
  have hzleR : (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) ≤ ρ := by
    rw [← norm_PNprod_term_eq hgt2 y]
    exact hzle
  have hprod : (0 : ℝ) ≤ Real.log (p : ℝ) * ((p : ℝ) ^ (-y.re) / ((p : ℝ) - 2)) :=
    mul_nonneg hlogpos (div_nonneg (Real.rpow_nonneg hpR.le _) (by linarith))
  have hinvpos : (0 : ℝ) ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [div_eq_mul_inv, norm_mul, h1]
  calc Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) *
          ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖
      = (Real.log (p : ℝ) * ((p : ℝ) ^ (-y.re) / ((p : ℝ) - 2))) *
          ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖ := by ring
    _ ≤ (Real.log (p : ℝ) * ((p : ℝ) ^ (-y.re) / ((p : ℝ) - 2))) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hprod
    _ ≤ (Real.log (p : ℝ) * ρ) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzleR hlogpos) hinvpos
    _ = (ρ / (1 - ρ)) * Real.log (p : ℝ) := by
        rw [div_eq_mul_inv]
        ring

/-- **The bound on the derivatives is summable.** -/
theorem summable_PNprod_log_deriv_bound {N : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) * Real.log (p : ℝ)) := by
  have h1 : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c)))) :=
    (summable_log_mul_rpow_neg hc).subtype _ |>.mul_left (9 / 2)
  have h2 : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      exceptionalFactorConst c * (p : ℝ) ^ (-(2 + c))) :=
    ((Real.summable_nat_rpow).mpr (by linarith)).subtype _ |>.mul_left (exceptionalFactorConst c)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (h1.add h2)
  · have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
    have hp3 : (3 : ℕ) ≤ (p : ℕ) := by omega
    have hlogpos : (0 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by
      have h : (1 : ℕ) ≤ (p : ℕ) := by omega
      exact_mod_cast h)
    have hρlt : (p : ℝ) ^ (-c) / ((p : ℝ) - 2) < 1 := PNprod_rho_lt_one hp3 hc
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hgt2
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
    exact mul_nonneg
      (div_nonneg (div_nonneg (Real.rpow_nonneg hpR.le _) (by linarith))
        (sub_nonneg.mpr hρlt.le)) hlogpos
  · have hprime := p.2.1
    have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
    have hp : (p : ℕ) = 3 ∨ 5 ≤ (p : ℕ) := by
      rcases hprime.eq_two_or_odd with h | h
      · omega
      · omega
    exact PNprod_deriv_bound_le hp hc

end BandCollapse
