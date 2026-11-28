import PNConv
import LogBound
import Dirichlet3
import Mathlib

/-!
# Proposition 4.4: the individual factors of the Euler product

For the holomorphy of `P_N` as a function of `w`: each factor
`1 + p^(-w)/(p-2)` is holomorphic in `w`, and has modulus greater than... more
precisely, the term `p^(-w)/(p-2)` has modulus less than 1 on `Re w > 0`, so the
factor is nonzero there. -/

open MeasureTheory

namespace BandCollapse

/-- The modulus of the term of `P_N`'s Euler product, on `Re w > 0`. -/
theorem norm_PNprod_term {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 0 < w.re) :
    ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ < 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := p.2.1.two_le
    have h3 := p.2.2.1
    exact_mod_cast (by omega : 3 ≤ (p : ℕ))
  have hpos : (0:ℝ) < (p : ℝ) := by linarith
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hnum : ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hden : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
    rw [hcast]
    have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < (p : ℝ) - 2)]
  rw [norm_div, hnum, hden, Real.rpow_neg hpos.le]
  have h1 : (1:ℝ) ≤ (p : ℝ) - 2 := by linarith
  have h2 : (1:ℝ) < (p : ℝ) ^ w.re := Real.one_lt_rpow (by linarith) hw
  rw [div_lt_one (by linarith : (0:ℝ) < (p : ℝ) - 2)]
  calc ((p : ℝ) ^ w.re)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    _ ≤ (p : ℝ) - 2 := h1

/-- **Each factor of `P_N` is nonzero on `Re w > 0`.** -/
theorem PNprod_factor_ne_zero {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 0 < w.re) :
    1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) ≠ 0 := by
  intro h
  have hz : (p : ℂ) ^ (-w) / ((p : ℂ) - 2) = -1 := by linear_combination h
  have := norm_PNprod_term p hw
  rw [hz, norm_neg, norm_one] at this
  exact lt_irrefl _ this


/-- **Each factor of `P_N` is holomorphic.** -/
theorem differentiableAt_PNprod_factor {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) (s : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) s := by
  have hp : (p : ℂ) ≠ 0 := by
    have : (p : ℕ) ≠ 0 := (p.2.1.pos).ne'
    exact_mod_cast this
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ ((-1 : ℂ) * w)) s :=
    (hasDerivAt_cpow_neg hp s).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-w)) s := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards with w
    rw [show (-1 : ℂ) * w = -w by ring]
  exact (differentiableAt_const (c := (1:ℂ))).add (h2.div_const _)


/-- **The term of `P_N`'s Euler product at `Re w > 1`.** -/
theorem PNprod_factor_re_pos {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 1 < w.re) :
    0 < (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re := by
  have hz := norm_PNprod_term p (by linarith : (0:ℝ) < w.re)
  have h1 : |((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re| ≤ ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ :=
    Complex.abs_re_le_norm _
  have h3 : |((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re| < 1 := lt_of_le_of_lt h1 hz
  have h2 : -1 < ((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re := (abs_lt.mp h3).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- **Each factor of `P_N` lies in the slit plane on `Re w > 1`.** -/
theorem PNprod_factor_mem_slitPlane {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 1 < w.re) :
    1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) ∈ Complex.slitPlane :=
  Or.inl (PNprod_factor_re_pos p hw)

/-- **The logarithm of each factor of `P_N` is holomorphic.** -/
theorem differentiableAt_log_PNprod_factor {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ
      (fun w : ℂ => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) s := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) s :=
    differentiableAt_PNprod_factor p s
  have hmem : (1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 2)) ∈ Complex.slitPlane :=
    PNprod_factor_mem_slitPlane p hs
  rcases hmem with h | h
  · exact h1.clog (Or.inl h)
  · exact h1.clog (Or.inr h)


/-- **The logarithmic derivative of a factor of `P_N`.** -/
theorem hasDerivAt_log_PNprod_factor {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt
      (fun w : ℂ => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (-((p : ℂ) ^ (-s) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2)) /
        (1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 2))) s := by
  have hp : (p : ℂ) ≠ 0 := by
    have : (p : ℕ) ≠ 0 := (p.2.1.pos).ne'
    exact_mod_cast this
  have hcast : ((p : ℝ) : ℂ) = (p : ℂ) := by simp
  have hderiv : HasDerivAt (fun w : ℂ => (p : ℂ) ^ (-w))
      (-((p : ℂ) ^ (-s) * Complex.log ((p : ℝ) : ℂ))) s := by
    have h1 : HasDerivAt (fun w : ℂ => (p : ℂ) ^ ((-1 : ℂ) * w))
        (-((p : ℂ) ^ ((-1 : ℂ) * s) * Complex.log ((p : ℝ) : ℂ))) s := by
      rw [← hcast]
      simpa [mul_neg] using hasDerivAt_cpow_neg hp s
    have h2 : (fun w : ℂ => (p : ℂ) ^ (-w)) =ᶠ[nhds s] (fun w : ℂ => (p : ℂ) ^ ((-1 : ℂ) * w)) := by
      filter_upwards with w
      rw [show (-1 : ℂ) * w = -w by ring]
    have h3 : (p : ℂ) ^ ((-1 : ℂ) * s) = (p : ℂ) ^ (-s) := by
      rw [show (-1 : ℂ) * s = -s by ring]
    rw [h3] at h1
    exact h1.congr_of_eventuallyEq h2
  have hf : HasDerivAt (fun w : ℂ => 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))
      (-((p : ℂ) ^ (-s) * Complex.log ((p : ℝ) : ℂ)) / ((p : ℂ) - 2)) s := by
    simpa using (hderiv.div_const ((p : ℂ) - 2)).const_add 1
  have hmem : (1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 2)) ∈ Complex.slitPlane :=
    PNprod_factor_mem_slitPlane p hs
  have := hf.clog hmem
  convert this using 2
  field_simp


/-- **The modulus of the term of `P_N`'s Euler product, sharply.** -/
theorem norm_PNprod_term_le_third {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 1 < w.re) :
    ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ ≤ 1 / 3 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := p.2.1.two_le
    have h3 := p.2.2.1
    exact_mod_cast (by omega : 3 ≤ (p : ℕ))
  have hpos : (0:ℝ) < (p : ℝ) := by linarith
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hnum : ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hden : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
    rw [hcast]
    have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < (p : ℝ) - 2)]
  rw [norm_div, hnum, hden, Real.rpow_neg hpos.le]
  have hden3 : (1:ℝ) ≤ (p : ℝ) - 2 := by linarith
  have hnum3 : ((p : ℝ) ^ w.re)⁻¹ ≤ 1 / 3 := by
    have h1 : (3:ℝ) ≤ (p : ℝ) ^ w.re := by
      have hp1 : (1:ℝ) ≤ (p : ℝ) := by linarith
      calc (3:ℝ) ≤ (p : ℝ) := by linarith
        _ = (p : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ w.re := Real.rpow_le_rpow_of_exponent_le hp1 hw.le
    have hX : (0:ℝ) < (p : ℝ) ^ w.re := Real.rpow_pos_of_pos hpos _
    rw [show (1:ℝ) / 3 = (3:ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ hX (by norm_num : (0:ℝ) < 3)).mpr h1
  calc ((p : ℝ) ^ w.re)⁻¹ / ((p : ℝ) - 2) ≤ ((p : ℝ) ^ w.re)⁻¹ / 1 := by
        gcongr
    _ ≤ 1 / 3 := by rw [div_one]; exact hnum3

/-- **Each factor is bounded away from zero, so its reciprocal is bounded.** -/
theorem norm_inv_PNprod_factor_le {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 1 < w.re) :
    ‖(1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))⁻¹‖ ≤ 2 := by
  have hz : ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ ≤ 1 / 3 := norm_PNprod_term_le_third p hw
  have hlow : (2:ℝ) / 3 ≤ ‖1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ := by
    have h := norm_sub_norm_le (1 : ℂ)
      (-((p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
    simp only [norm_neg, norm_one, sub_neg_eq_add] at h
    linarith
  rw [norm_inv]
  have hpos : (0:ℝ) < ‖1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ := by linarith
  rw [← one_div, div_le_iff₀ hpos]
  nlinarith


/-- **The logarithmic-derivative bound is summable over the primes.** -/
theorem summable_PNprod_log_deriv_bound {N : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (3 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / ((p : ℝ) - 2))) := by
  have hd : 0 < (s.re - 1) / 2 := by linarith
  have hbase : Summable (fun n : ℕ =>
      Real.log n * (n : ℝ) ^ (-(1 + (s.re - 1) / 2))) :=
    summable_log_mul_rpow_neg hd
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((hbase.subtype _).mul_left (3 / 2))
  · have hp2 : (2:ℝ) ≤ (p : ℝ) := by
      exact_mod_cast p.2.1.two_le
    have hpos : (0:ℝ) < (p : ℝ) := by linarith
    have hlog : (0:ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have h1 : (0:ℝ) ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg hpos.le _
    have h2 : (0:ℝ) ≤ (p : ℝ) - 2 := by linarith
    have h3 : (0:ℝ) ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / ((p : ℝ) - 2) := by
      apply div_nonneg (mul_nonneg hlog h1) h2
    linarith
  · have hp3 : (3:ℝ) ≤ (p : ℝ) := by
      have h2 := p.2.1.two_le
      have h3 := p.2.2.1
      exact_mod_cast (by omega : 3 ≤ (p : ℕ))
    have hpos : (0:ℝ) < (p : ℝ) := by linarith
    have hlog : (0:ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden : (1:ℝ) ≤ (p : ℝ) - 2 := by linarith
    have hdiv : (p : ℝ) ^ (-s.re) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ (-s.re) := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < (p : ℝ) - 2)]
      nlinarith [Real.rpow_pos_of_pos hpos (-s.re), hden]
    have hexp : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 + (s.re - 1) / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      linarith
    have hstep : Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / ((p : ℝ) - 2)
        ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + (s.re - 1) / 2)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans hdiv hexp) hlog
    have hnonneg : (0:ℝ) ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / ((p : ℝ) - 2) := by
      apply div_nonneg (mul_nonneg hlog (Real.rpow_nonneg hpos.le _)) (by linarith)
    exact mul_le_mul_of_nonneg_left hstep (by norm_num)


/-- **The logarithm series of `P_N` is summable.** -/
theorem summable_log_PNprod {N : ℕ} {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) := by
  have hz : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) := summable_PNprod_term hw
  refine Summable.of_norm_bounded (g := fun p => (3 / 2) *
    ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖) (hz.norm.mul_left (3 / 2)) (fun p => ?_)
  refine le_trans (Complex.norm_log_one_add_half_le_self ?_) le_rfl
  exact (norm_PNprod_term_le_third p hw).trans (by norm_num)


/-- **`P_N` is the exponential of its logarithm series.** -/
theorem PNprod_eq_exp_log {N : ℕ} {w : ℂ} (hw : 1 < w.re) :
    PNprod N w = Complex.exp (∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
      Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) := by
  rw [PNprod, ← Complex.cexp_tsum_eq_tprod]
  · intro p
    exact PNprod_factor_ne_zero p (by linarith : (0:ℝ) < w.re)
  · exact summable_log_PNprod hw


end BandCollapse