import PNFactor
import Dirichlet3
import LogBound
import HalfPlane
import Mathlib

/-!
# The logarithmic derivative of a factor of P_N, bounded

The bound that makes the logarithm series of `P_N` differentiable:

  |-(p^(-y) log p/(p-2)) / (1 + p^(-y)/(p-2))|
    <= 2 log p p^(-Re y)/(p-2),

using |z| <= 1/3 and |(1+z)^(-1)| <= 2 from the previous rounds. -/

open MeasureTheory

namespace BandCollapse

/-- **The logarithmic derivative is bounded.** -/
theorem norm_deriv_log_PNprod_factor_le {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {y : ℂ} (hy : 1 < y.re) :
    ‖-((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2)) /
        (1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))‖
      ≤ 2 * (Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2)) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := p.2.1.two_le
    have h3 := p.2.2.1
    exact_mod_cast (by omega : 3 ≤ (p : ℕ))
  have hpos : (0:ℝ) < (p : ℝ) := by linarith
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hlogC : Complex.log ((p : ℝ) : ℂ) = (Real.log (p : ℝ) : ℂ) :=
    (Complex.ofReal_log hpos.le).symm
  have hlogpos : (0:ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hden : (1:ℝ) ≤ (p : ℝ) - 2 := by linarith
  have hnumcast : -(p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2)
      = -(((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ)) / ((p : ℂ) - 2)) := by ring
  have hinv : ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖ ≤ 2 :=
    norm_inv_PNprod_factor_le p hy
  rw [div_eq_mul_inv, norm_mul]
  have h1 : ‖-((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2))‖
      = Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) := by
    rw [norm_neg, norm_div, norm_mul, hlogC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogpos]
    have hpow : ‖(p : ℂ) ^ (-y)‖ = (p : ℝ) ^ (-y.re) := by
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    have hdenn : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
      rw [hcast]
      have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0:ℝ) < (p : ℝ) - 2)]
    rw [hpow, hdenn]
    ring
  rw [h1]
  have hnn : (0:ℝ) ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) := by
    apply div_nonneg (mul_nonneg hlogpos (Real.rpow_nonneg hpos.le _)) (by linarith)
  nlinarith

end BandCollapse