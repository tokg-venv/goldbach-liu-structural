import PNLogDeriv
import HalfPlane
import Mathlib

/-!
# Proposition 4.4: the Euler product P_N is holomorphic

P_N = exp(sum_p log(1 + p^(-w)/(p-2))) by PNprod_eq_exp_log, the log series is a
series of holomorphic functions with a summable bound on the derivatives, so it is
holomorphic by hasDerivAt_tsum_of_isPreconnected, and the exponential of a
holomorphic function is holomorphic. -/

open MeasureTheory

namespace BandCollapse

/-- **`P_N` is holomorphic on `Re w > 1`.** -/
theorem PNprod_differentiableAt {N : ℕ} {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ => PNprod N w) s := by
  classical
  set d : ℝ := (s.re - 1) / 2 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have hsd : 1 < 1 + d := by linarith
  have hmem : s ∈ {y : ℂ | 1 + d < y.re} := by
    simp only [Set.mem_setOf_eq, hd_def]
    linarith
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (3 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + d)) / ((p : ℝ) - 2))) :=
    summable_PNprod_log_deriv_bound (N := N) (s := ((1 + d : ℝ) : ℂ)) (by simpa using hsd)
  have hu : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      2 * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + d)) / ((p : ℝ) - 2))) := by
    refine (hbase.mul_left (4 / 3)).congr (fun p => ?_)
    ring
  have hL : DifferentiableAt ℂ (fun w : ℂ =>
      ∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
        Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) s := by
    refine (hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
      (u := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
        2 * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + d)) / ((p : ℝ) - 2)))
      (t := {y : ℂ | 1 + d < y.re})
      (g := fun p w => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (g' := fun p w => -((p : ℂ) ^ (-w) * Complex.log ((p : ℝ) : ℂ) /
        ((p : ℂ) - 2)) / (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      hu (isOpen_re_gt (1 + d)) (isPreconnected_re_gt (1 + d)) ?_ ?_ hmem ?_ hmem).differentiableAt
    · intro p y hy
      simp only [Set.mem_setOf_eq] at hy
      exact hasDerivAt_log_PNprod_factor p (by linarith)
    · intro p y hy
      simp only [Set.mem_setOf_eq] at hy
      have hy1 : (1:ℝ) < y.re := by linarith
      refine le_trans (norm_deriv_log_PNprod_factor_le p hy1) ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have h2 := p.2.1.two_le
        have h3 := p.2.2.1
        exact_mod_cast (by omega : 3 ≤ (p : ℕ))
      have hpos : (0:ℝ) < (p : ℝ) := by linarith
      have hlogpos : (0:ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hdecay : (p : ℝ) ^ (-y.re) ≤ (p : ℝ) ^ (-(1 + d)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        linarith
      have hden : (1:ℝ) ≤ (p : ℝ) - 2 := by linarith
      have hstep : Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2)
          ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + d)) / ((p : ℝ) - 2) := by
        apply div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left hdecay hlogpos
      have hnn : (0:ℝ) ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) := by
        apply div_nonneg (mul_nonneg hlogpos (Real.rpow_nonneg hpos.le _)) (by linarith)
      nlinarith
    · exact summable_log_PNprod (w := s) hs
  have hcomp : DifferentiableAt ℂ
      (fun w : ℂ => Complex.exp (∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
        Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))) s :=
    Complex.differentiableAt_exp.comp s hL
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_re_gt 1).mem_nhds hs] with w hw
  exact PNprod_eq_exp_log (by simpa using hw)

end BandCollapse