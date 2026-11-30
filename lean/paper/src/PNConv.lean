import PNProd
import Mathlib

/-!
# Proposition 4.4: convergence of the Euler product P_N

`P_N(w)` is `prod over odd primes p not dividing N of (1 + p^(-w)/(p-2))`.  The terms are
summable for `Re w > 0`: `|p^(-w)/(p-2)| = p^(-Re w)/(p-2) ≤ 3 p^(-(1+Re w))` because
`p/(p-2) ≤ 3` for `p ≥ 3`.  (`sum_n n^(-Re w)` converges only for `Re w > 1`; the factor
`1/(p-2)` is what buys the half-plane.)  `Complex.multipliable_one_add_of_summable` turns
summability into a convergent product.

The file records the elementary bounds on `ρ_p := p^(-c)/(p-2)` that `PNFactor` and
`PNLogDeriv` use: `p^(-c) ≤ 1`, `ρ_p < 1` for `p ≥ 3`, and `ρ_p ≤ 1/3` for `p ≥ 5`. -/

open MeasureTheory

namespace BandCollapse

/-- The size of an Euler-product term, written with real numbers. -/
theorem norm_PNprod_term_eq {p : ℕ} (hp : 2 < p) (w : ℂ) :
    ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ = (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2) := by
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hnum : ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hden : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
    rw [hcast]
    have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [norm_div, hnum, hden]

/-- `p^(-σ) ≤ 1` for `σ ≥ 0`. -/
theorem rpow_neg_re_le_one {p : ℕ} (hp : 0 < p) {σ : ℝ} (hσ : 0 ≤ σ) : (p : ℝ) ^ (-σ) ≤ 1 := by
  calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt hp) (by linarith)
    _ = 1 := Real.rpow_zero _

/-- The bound `p^(-σ)/(p-2) ≤ 3 p^(-(1+σ))` for `p ≥ 3`. -/
theorem PNprod_term_le_three_mul {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (_hσ : 0 < σ) :
    (p : ℝ) ^ (-σ) / ((p : ℝ) - 2) ≤ 3 * (p : ℝ) ^ (-(1 + σ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by
    have : (0 : ℕ) < p := by omega
    exact_mod_cast this
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpowne : (p : ℝ) ≠ 0 := by linarith
  have hspl : (p : ℝ) ^ (-(1 + σ)) = (p : ℝ) ^ (-σ) / (p : ℝ) := by
    rw [eq_div_iff hpowne, ← Real.rpow_add_one hpowne]
    congr 1
    ring
  rw [hspl]
  have hkey : (1 : ℝ) / ((p : ℝ) - 2) ≤ 3 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2) hpR]
    nlinarith
  calc (p : ℝ) ^ (-σ) / ((p : ℝ) - 2)
      = (p : ℝ) ^ (-σ) * (1 / ((p : ℝ) - 2)) := by ring
    _ ≤ (p : ℝ) ^ (-σ) * (3 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hpR.le _)
    _ = 3 * ((p : ℝ) ^ (-σ) / (p : ℝ)) := by ring

/-- `ρ_p < 1` for `p ≥ 3`. -/
theorem PNprod_rho_lt_one {p : ℕ} (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c) :
    (p : ℝ) ^ (-c) / ((p : ℝ) - 2) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (1 : ℕ) < p := by omega
    exact_mod_cast this
  have hp2 : (2 : ℝ) < (p : ℝ) := by
    have : (2 : ℕ) < p := by omega
    exact_mod_cast this
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpowlt : (p : ℝ) ^ (-c) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (-c : ℝ) < 0 by linarith)
    rw [Real.rpow_zero] at h
    exact h
  have hle : (1 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  exact (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (lt_of_lt_of_le hpowlt hle)

/-- `ρ_p = p^(-c)/(p-2) ≤ 1/3` for `p ≥ 5`. -/
theorem PNprod_rho_le_third_of_five {p : ℕ} (hp : 5 ≤ p) {c : ℝ} (hc : 0 < c) :
    (p : ℝ) ^ (-c) / ((p : ℝ) - 2) ≤ 1 / 3 := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp3 : (3 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  have hpowle : (p : ℝ) ^ (-c) ≤ 1 := by
    calc (p : ℝ) ^ (-c) ≤ (p : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  calc (p : ℝ) ^ (-c) / ((p : ℝ) - 2) ≤ 1 / ((p : ℝ) - 2) :=
        div_le_div_of_nonneg_right hpowle (by linarith)
    _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- **The terms of `P_N`'s Euler product are summable for `Re w > 0`.** -/
theorem summable_PNprod_term {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + w.re))) :=
    (Real.summable_nat_rpow).mpr (by linarith)
  refine Summable.of_norm_bounded
    (g := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} => 3 * (p : ℝ) ^ (-(1 + w.re)))
    ((hbase.subtype _).mul_left 3) (fun p => ?_)
  rw [norm_PNprod_term_eq p.2.2.1 w]
  exact PNprod_term_le_three_mul (p := (p : ℕ)) (by omega) hw

/-- **`P_N`'s Euler product converges for `Re w > 0`.** -/
theorem multipliable_PNprod {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) :=
  Complex.multipliable_one_add_of_summable (summable_PNprod_term hw)

end BandCollapse
