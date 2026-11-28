import DirichletDiff
import DerivBound
import Dirichlet2
import Mathlib

/-!
# Differentiability of a Dirichlet series

The assembly: with `|a n| <= C n^eps` and `Re s > 1 + 2 eps`, the Dirichlet
series `s |-> sum_n a n n^(-s)` is differentiable, with termwise derivative.

Every implicit argument of `hasDerivAt_tsum_of_isPreconnected` is named -- F and
g and g' in particular -- because leaving any of them implicit leaves a stuck
`NormedSpace Complex ?m` and the call does not elaborate. -/

open MeasureTheory

namespace BandCollapse

/-- **A Dirichlet series is differentiable on its half-plane of convergence.** -/
theorem hasDerivAt_dirichlet {a : ℕ → ℂ} {C eps : ℝ} (hC : 0 ≤ C)
    (heps : 0 < eps) (h0 : a 0 = 0)
    (h : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ eps) {s : ℂ} (hs : 1 + 2 * eps < s.re) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, a n * (n : ℂ) ^ ((-1 : ℂ) * w))
      (∑' n : ℕ, a n * ((n : ℂ) ^ ((-1 : ℂ) * s) * Complex.log (n : ℂ) * (-1))) s := by
  classical
  have hs' : 1 + eps < s.re := by linarith
  have hg : ∀ n : ℕ, ∀ y ∈ {y : ℂ | 1 + 2 * eps < y.re},
      HasDerivAt (fun w : ℂ => a n * (n : ℂ) ^ ((-1 : ℂ) * w))
        (a n * ((n : ℂ) ^ ((-1 : ℂ) * y) * Complex.log (n : ℂ) * (-1))) y := by
    intro n y _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simpa using hasDerivAt_dirichlet_zero a h0 y
    · exact (hasDerivAt_cpow_neg (Nat.cast_ne_zero.mpr hn.ne') y).const_mul (a n)
  have hg0 : Summable (fun n : ℕ => a n * (n : ℂ) ^ ((-1 : ℂ) * s)) := by
    have hsum : Summable (fun n : ℕ => a n / (n : ℂ) ^ s) :=
      summable_div_cpow_of_growth hC heps h0 h hs'
    refine hsum.congr (fun n => ?_)
    rw [show (-1 : ℂ) * s = -s by ring, Complex.cpow_neg, div_eq_mul_inv]
  exact hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
    (u := fun n : ℕ => C * (Real.log n * (n : ℝ) ^ (-(1 + eps))))
    (t := {y : ℂ | 1 + 2 * eps < y.re})
    (g := fun n y => a n * (n : ℂ) ^ ((-1 : ℂ) * y))
    (g' := fun n y => a n * ((n : ℂ) ^ ((-1 : ℂ) * y) * Complex.log (n : ℂ) * (-1)))
    ((summable_log_mul_rpow_neg heps).mul_left C)
    (isOpen_re_gt _) (isPreconnected_re_gt _)
    hg (fun n y hy => norm_deriv_dirichlet_le hC heps h0 h hy n) hs hg0 hs

end BandCollapse