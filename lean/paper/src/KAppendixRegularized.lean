/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixCoeff

set_option autoImplicit false

/-! # Abel-regularised density for the dyadic scales in Appendix K -/

noncomputable section

namespace BandCollapse

/-- The scale at the j-th dyadic level and the l-th positive Dirichlet index. -/
def etaScale (N j l : ℕ) : ℝ :=
  (N : ℝ) * (l + 1 : ℝ) / (2 : ℝ) ^ (j + 1)

/-- The real weight of a dyadic level in the damped scale sum. -/
def etaScaleWeight (ρ : ℝ) (j : ℕ) : ℝ :=
  ρ ^ j / (2 : ℝ) ^ (j + 1)

/-- The Dirichlet factor after damping eta and the dyadic expansion. -/
def etaScaleDensityFactor (N : ℕ) (ε ρ : ℝ) (w : ℂ) : ℂ :=
  (2 : ℂ) ^ (w - 1) * (1 - (ρ : ℂ) * (2 : ℂ) ^ (w - 1))⁻¹ *
    etaEps ε w * PNprod N w

/-- The density of the regularised kernel. -/
def etaScaleDensity (N : ℕ) (ε ρ : ℝ) (w : ℂ) : ℂ :=
  -(singularSeries N : ℂ) * etaScaleDensityFactor N ε ρ w

theorem etaScale_pos {N : ℕ} (hN : 0 < N) (j l : ℕ) : 0 < etaScale N j l := by
  unfold etaScale
  positivity

private theorem norm_etaScaleRatio_lt_one {ρ : ℝ} {w : ℂ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hw : w.re < 1) :
    ‖(ρ : ℂ) * (2 : ℂ) ^ (w - 1)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ₀]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hw' : (w - 1).re < 0 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  calc
    _ ≤ (2 : ℝ) ^ (w - 1).re := mul_le_of_le_one_left (by positivity) hρ₁
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hw'

private theorem etaScaleTerm_factor (N j l : ℕ) (ρ : ℝ) (w : ℂ) :
    (etaScaleWeight ρ j : ℂ) * (etaScale N j l : ℂ) ^ (-w) =
      (N : ℂ) ^ (-w) * (2 : ℂ) ^ (w - 1) *
        ((ρ : ℂ) * (2 : ℂ) ^ (w - 1)) ^ j * (l + 1 : ℂ) ^ (-w) := by
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have h2w1 : (2 : ℂ) ^ (w - 1) = (2 : ℂ) ^ w / 2 := by
    rw [Complex.cpow_sub _ _ htwo, Complex.cpow_one]
  unfold etaScaleWeight etaScale
  rw [Complex.ofReal_div, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast
  have hp : ((2 : ℂ) ^ (j + 1)) ^ (-w) = ((2 : ℂ) ^ (-w)) ^ (j + 1) := by
    have h := Complex.cpow_mul_ofReal_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (↑(j + 1) : ℝ) (-w)
    simpa only [Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.cpow_nat_mul] using h.symm
  rw [hp, Complex.cpow_neg (2 : ℂ), inv_pow, div_inv_eq_mul,
    h2w1, mul_pow, div_pow, pow_succ, pow_succ ((2 : ℂ) ^ w)]
  ring

/-- A single term of the damped density expansion, indexed by a dyadic level and a positive Dirichlet index. -/
def etaScaleDensityTerm (N : ℕ) (ε ρ : ℝ) (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  (etaScaleWeight ρ p.1 : ℂ) * cCoeffAbel ε N (p.2 + 1) *
    (etaScale N p.1 p.2 : ℂ) ^ (-w)

/-- Absolute convergence whenever the Dirichlet series and the dyadic ratio converge. -/
theorem summable_norm_etaScaleDensityTerm_of_dirichlet (N : ℕ) {ε ρ : ℝ} {w : ℂ}
    (hq' : ‖(ρ : ℂ) * (2 : ℂ) ^ (w - 1)‖ < 1)
    (hc : Summable (fun l : ℕ => ‖cCoeffAbel ε N l * (l : ℂ)^(-w)‖)) :
    Summable (fun p => ‖etaScaleDensityTerm N ε ρ w p‖) := by
  let q := (ρ : ℂ) * (2 : ℂ) ^ (w - 1)
  let b := fun l : ℕ => cCoeffAbel ε N (l + 1) * (l + 1 : ℂ) ^ (-w)
  have hq : Summable (fun j : ℕ => ‖q‖ ^ j) :=
    summable_geometric_of_lt_one (norm_nonneg _) hq'
  have hb : Summable (fun l => ‖b l‖) := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 hc
  refine ((hq.mul_of_nonneg hb (fun _ => by positivity) (fun _ => norm_nonneg _)).mul_left
    ‖(N : ℂ) ^ (-w) * (2 : ℂ) ^ (w - 1)‖).congr fun p => ?_
  unfold etaScaleDensityTerm
  rw [mul_right_comm, etaScaleTerm_factor]
  dsimp [q, b]
  simp only [norm_mul, norm_pow]
  ring

/-- Absolute convergence of the damped two-index density expansion. -/
theorem summable_norm_etaScaleDensityTerm (N : ℕ) {ε ρ : ℝ} {w : ℂ}
    (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    Summable (fun p => ‖etaScaleDensityTerm N ε ρ w p‖) :=
  summable_norm_etaScaleDensityTerm_of_dirichlet N (norm_etaScaleRatio_lt_one hρ₀ hρ₁ hw₁)
    (summable_norm_cCoeffAbel N hε hw₀)

/-- The density expansion throughout its region of absolute convergence. -/
theorem etaScaleDensityFactor_eq_tsum_of_dirichlet (N : ℕ) {ε ρ : ℝ} {w : ℂ}
    (hq' : ‖(ρ : ℂ) * (2 : ℂ) ^ (w - 1)‖ < 1)
    (hc : Summable (fun l : ℕ => ‖cCoeffAbel ε N l * (l : ℂ)^(-w)‖))
    (hdir : etaEps ε w * PNprod N w = ∑' l : ℕ, cCoeffAbel ε N l * (l : ℂ)^(-w)) :
    (N : ℂ) ^ (-w) * etaScaleDensityFactor N ε ρ w =
      ∑' p : ℕ × ℕ, etaScaleDensityTerm N ε ρ w p := by
  let q := (ρ : ℂ) * (2 : ℂ) ^ (w - 1)
  let b := fun l : ℕ => cCoeffAbel ε N (l + 1) * (l + 1 : ℂ) ^ (-w)
  have hq : Summable (fun j : ℕ => ‖q ^ j‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one
      (norm_nonneg q) hq'
  have hb : Summable (fun l => ‖b l‖) := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 hc
  have hs : HasSum b (etaEps ε w * PNprod N w) := by
    rw [hdir]
    have hfull := hc.of_norm
    rw [hfull.tsum_eq_zero_add]
    simp only [show cCoeffAbel ε N 0 = 0 by simp [cCoeffAbel], zero_mul, zero_add]
    simpa only [b, Nat.cast_add, Nat.cast_one] using hb.of_norm.hasSum
  have habs := hq.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ => q ^ p.1 * b p.2) :=
    habs.of_norm_bounded fun p => by rw [norm_mul]
  have hsum := ((hasSum_geometric_of_norm_lt_one
    hq').mul hs hprod).mul_left
      ((N : ℂ) ^ (-w) * (2 : ℂ) ^ (w - 1))
  have heq (p : ℕ × ℕ) : (N : ℂ) ^ (-w) * (2 : ℂ) ^ (w - 1) * (q ^ p.1 * b p.2) =
      etaScaleDensityTerm N ε ρ w p := by
    unfold etaScaleDensityTerm
    rw [mul_right_comm (etaScaleWeight ρ p.1 : ℂ), etaScaleTerm_factor]
    simp only [q, b]
    ring
  have hs' : HasSum (etaScaleDensityTerm N ε ρ w)
      ((N : ℂ) ^ (-w) * (2 : ℂ) ^ (w - 1) * ((1 - q)⁻¹ * (etaEps ε w * PNprod N w))) := by
    rw [← funext heq]
    exact hsum
  rw [hs'.tsum_eq]
  unfold etaScaleDensityFactor q
  ring

/-- The regularised density factor, including N^{-w}, is a sum over real positive scales. -/
theorem etaScaleDensityFactor_eq_tsum (N : ℕ) {ε ρ : ℝ} {w : ℂ}
    (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    (N : ℂ) ^ (-w) * etaScaleDensityFactor N ε ρ w =
      ∑' p : ℕ × ℕ, etaScaleDensityTerm N ε ρ w p :=
  etaScaleDensityFactor_eq_tsum_of_dirichlet N (norm_etaScaleRatio_lt_one hρ₀ hρ₁ hw₁)
    (summable_norm_cCoeffAbel N hε hw₀) (etaEps_mul_PNprod_eq_tsum_cCoeffAbel N hε hw₀)

theorem conj_cCoeffAbel (ε : ℝ) (N l : ℕ) :
    starRingEnd ℂ (cCoeffAbel ε N l) = cCoeffAbel ε N l := by
  simp only [cCoeffAbel, map_sum, map_mul, PNcoeff_eq_ofReal, Complex.conj_ofReal,
    etaAbelCoeff, etaCoeff, map_pow, map_neg, map_one, apply_ite, map_zero]

/-- Removing both damping factors recovers the continued density on the
strip used for the scale expansion. -/
theorem etaScaleDensity_zero_one (N : ℕ) {w : ℂ} (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    etaScaleDensity N 0 1 w = SNc N w := by
  let q := (2 : ℂ) ^ (w - 1)
  have hq : q ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  have hqnorm : ‖q‖ < 1 := by
    simpa [q] using norm_etaScaleRatio_lt_one (ρ := 1) (w := w) zero_le_one le_rfl hw₁
  have hden : 1 - q ≠ 0 := by
    intro h
    have h' : q = 1 := (sub_eq_zero.mp h).symm
    simp [h'] at hqnorm
  have hwne : w ≠ 1 := by rintro rfl; simp at hw₁
  have hpow : (2 : ℂ) ^ (1 - w) = q⁻¹ := by
    rw [show 1 - w = -(w - 1) by ring, Complex.cpow_neg]
  unfold etaScaleDensity etaScaleDensityFactor SNc
  simp only [Complex.ofReal_one, one_mul]
  rw [show etaEps 0 w = eta w from rfl, eta_eq_zeta_factor_of_re_pos hw₀ hwne, hpow]
  change -(singularSeries N : ℂ) * (q * (1 - q)⁻¹ * ((1 - q⁻¹) * riemannZeta w) *
    PNprod N w) = (singularSeries N : ℂ) * riemannZeta w * PNprod N w
  field_simp [hq, hden]
  ring

end BandCollapse
