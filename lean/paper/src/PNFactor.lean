import PNConv
import Dirichlet3
import Mathlib

/-!
# Proposition 4.4: the individual factors of the Euler product

For the holomorphy of `P_N` as a function of `w`: each factor `1 + p^(-w)/(p-2)` is
holomorphic in `w`, the term `p^(-w)/(p-2)` has modulus less than 1 on `Re w > 0`, so the
factor has positive real part and lies in the slit plane there, and its logarithm is
holomorphic.  The logarithms of the factors are summable on `Re w > 0`, so `P_N` is the
exponential of its logarithm series there.

For the summability of the logarithms, `norm_log_one_add_half_le_self` serves every prime
`p ≥ 5` (there `|z_p| ≤ 1/3`).  The only prime where `|z_p| > 1/2` can occur is `p = 3`; that
single term is bounded with `norm_log_one_add_le`, which only needs `|z| < 1`, and is absorbed
into the majorant through a constant depending on `w` times the summable weight
`p^(-(2+Re w))`. -/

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
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 0 < w.re) :
    0 < (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re := by
  have hz := norm_PNprod_term p (by linarith : (0:ℝ) < w.re)
  have h1 : |((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re| ≤ ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ :=
    Complex.abs_re_le_norm _
  have h3 : |((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re| < 1 := lt_of_le_of_lt h1 hz
  have h2 : -1 < ((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re := (abs_lt.mp h3).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- **Each factor of `P_N` lies in the slit plane on `Re w > 0`.** -/
theorem PNprod_factor_mem_slitPlane {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 0 < w.re) :
    1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) ∈ Complex.slitPlane :=
  Or.inl (PNprod_factor_re_pos p hw)

/-- **The logarithm of each factor of `P_N` is holomorphic.** -/
theorem differentiableAt_log_PNprod_factor {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {s : ℂ} (hs : 0 < s.re) :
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
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {s : ℂ} (hs : 0 < s.re) :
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

/-- **The logarithms of the factors of `P_N` are summable for `Re w > 0`.**
For `|z_p| ≤ 1/2` one uses `norm_log_one_add_half_le_self`.  The only prime where that can fail is
`p = 3`; its single term is absorbed into the majorant through the constant `K` (which depends on
`w` only) times the summable weight `p^(-(2+Re w))`. -/
theorem summable_log_PNprod {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) := by
  have hz : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) := summable_PNprod_term (N := N) (w := w) hw
  set r : ℝ := (3 : ℝ) ^ (-w.re) with hr
  have hrpos : (0 : ℝ) < r := by
    rw [hr]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hrlt : r < 1 := by
    rw [hr]
    have hlt : (3 : ℝ) ^ (-w.re) < (3 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at hlt
    exact hlt
  have hnorm3 : ‖((3 : ℕ) : ℂ) ^ (-w) / (((3 : ℕ) : ℂ) - 2)‖ = r := by
    rw [norm_PNprod_term_eq (by norm_num) w]
    norm_num
    exact hr.symm
  set K : ℝ := (3 : ℝ) ^ (2 + w.re) * r ^ 2 / (2 * (1 - r)) with hK
  have hK0 : (0 : ℝ) ≤ K := by
    rw [hK]
    positivity
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℝ) ^ (-(2 + w.re))) := ((Real.summable_nat_rpow).mpr (by linarith)).subtype _
  refine Summable.of_norm_bounded
    (g := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (3 / 2) * ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ + K * (p : ℝ) ^ (-(2 + w.re)))
    ((hz.norm.mul_left (3 / 2)).add (hbase.mul_left K)) (fun p => ?_)
  have hpz : ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ < 1 := norm_PNprod_term p hw
  have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
  have hnn : (0 : ℝ) ≤ K * (p : ℝ) ^ (-(2 + w.re)) := by positivity
  by_cases hhalf : ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ ≤ 1 / 2
  · linarith [Complex.norm_log_one_add_half_le_self hhalf]
  · -- the only prime with `|z_p| > 1/2` is `p = 3`
    have hbig : (1 : ℝ) / 2 < (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2) := by
      rw [← norm_PNprod_term_eq hgt2 w]
      exact lt_of_not_ge hhalf
    have hle : (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2) ≤ 1 / ((p : ℝ) - 2) :=
      div_le_div_of_nonneg_right (rpow_neg_re_le_one (Nat.zero_lt_of_lt hgt2) hw.le)
        (by linarith)
    have hbig' : (1 : ℝ) / 2 < 1 / ((p : ℝ) - 2) := lt_of_lt_of_le hbig hle
    have hkey := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mp hbig'
    have hpreal : (p : ℝ) < 4 := by linarith
    have hp3eq : (p : ℕ) = 3 := by
      have : (p : ℕ) < 4 := by exact_mod_cast hpreal
      have hge3 : (3 : ℕ) ≤ (p : ℕ) := by exact_mod_cast hgt2
      omega
    obtain ⟨val, hprime, _, _⟩ := p
    have hval : val = 3 := hp3eq
    show ‖Complex.log (1 + (val : ℂ) ^ (-w) / ((val : ℂ) - 2))‖ ≤
      (3 / 2) * ‖(val : ℂ) ^ (-w) / ((val : ℂ) - 2)‖ + K * (val : ℝ) ^ (-(2 + w.re))
    have hpz3 : ‖(val : ℂ) ^ (-w) / ((val : ℂ) - 2)‖ < 1 := hpz
    rw [hval] at hpz3 ⊢
    have h1 := Complex.norm_log_one_add_le hpz3
    rw [hnorm3] at h1 ⊢
    have hKv : K * ((3 : ℕ) : ℝ) ^ (-(2 + w.re)) = r ^ 2 / (2 * (1 - r)) := by
      rw [hK]
      push_cast
      have hcancel : (3 : ℝ) ^ (2 + w.re) * (3 : ℝ) ^ (-(2 + w.re)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        simp
      field_simp
      exact hcancel
    rw [hKv]
    have hr1 : (1 - r : ℝ) ≠ 0 := by linarith
    have hconv : r ^ 2 * (1 - r)⁻¹ / 2 = r ^ 2 / (2 * (1 - r)) := by
      rw [inv_eq_one_div]
      field_simp
    rw [hconv] at h1
    have hle' : r ≤ (3 / 2) * r := by nlinarith
    linarith

/-- **`P_N` is the exponential of its logarithm series, on `Re w > 0`.** -/
theorem PNprod_eq_exp_log {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    PNprod N w = Complex.exp (∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
      Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) := by
  rw [PNprod, ← Complex.cexp_tsum_eq_tprod]
  · intro p
    exact PNprod_factor_ne_zero p (by linarith : (0 : ℝ) < w.re)
  · exact summable_log_PNprod hw

end BandCollapse
