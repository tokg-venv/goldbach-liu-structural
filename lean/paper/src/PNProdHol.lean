import PNLogDeriv
import HalfPlane
import Mathlib

/-!
# Proposition 4.4: the Euler product P_N is holomorphic

`P_N = exp(sum_p log(1 + p^(-w)/(p-2)))` by `PNprod_eq_exp_log`, the log series is a series of
holomorphic functions with a summable bound on the derivatives, so it is holomorphic by
`hasDerivAt_tsum_of_isPreconnected`, and the exponential of a holomorphic function is
holomorphic.  Everything holds on `Re w > 0`, which is the half-plane Proposition 4.4's strip
`Re (s + z) > 0` actually gives. -/

open MeasureTheory

namespace BandCollapse

/-- **`P_N` is holomorphic on `Re w > 0`.** -/
theorem PNprod_differentiableAt {N : ℕ} {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ => PNprod N w) s := by
  classical
  set c : ℝ := s.re / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hmem : s ∈ {y : ℂ | c < y.re} := by
    simp only [Set.mem_ofPred_eq, hc_def]
    linarith
  have hL : DifferentiableAt ℂ (fun w : ℂ =>
      ∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
        Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) s := by
    refine (hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
      (u := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
        (((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) * Real.log (p : ℝ))
      (t := {y : ℂ | c < y.re})
      (g := fun p w => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (g' := fun p w => -((p : ℂ) ^ (-w) * Complex.log ((p : ℝ) : ℂ) /
        ((p : ℂ) - 2)) / (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (summable_PNprod_log_deriv_bound hc) (isOpen_re_gt c) (isPreconnected_re_gt c)
      ?_ ?_ hmem ?_ hmem).differentiableAt
    · intro p y hy
      simp only [Set.mem_ofPred_eq] at hy
      exact hasDerivAt_log_PNprod_factor p (by linarith)
    · intro p y hy
      simp only [Set.mem_ofPred_eq] at hy
      exact norm_deriv_log_PNprod_factor_le p hy.le hc
    · exact summable_log_PNprod hs
  have hcomp : DifferentiableAt ℂ
      (fun w : ℂ => Complex.exp (∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
        Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))) s :=
    Complex.differentiableAt_exp.comp s hL
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_re_gt 0).mem_nhds hs] with w hw
  exact PNprod_eq_exp_log (by simpa using hw)

end BandCollapse
