import Mathlib

/-!
# Convergence of Dirichlet series with bounded coefficients

Mathlib's `LSeries` has no convergence lemmas built on top of it (only the
zeta-specific ones), so the Dirichlet series needed for `D_N` are set up here.
The base case is Mathlib's complex `p`-series,
`Complex.summable_one_div_nat_cpow`. -/

open MeasureTheory

namespace BandCollapse

/-- **Bounded coefficients: convergence for `Re s > 1`.** -/
theorem summable_div_cpow_of_bounded {a : ℕ → ℂ} {C : ℝ}
    (h : ∀ n : ℕ, ‖a n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => a n / (n : ℂ) ^ s) := by
  have hbase : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  have hg : Summable (fun n : ℕ => C * ‖1 / (n : ℂ) ^ s‖) :=
    hbase.norm.mul_left C
  refine Summable.of_norm_bounded hg (fun n => ?_)
  rw [norm_div]
  calc ‖a n‖ / ‖(n : ℂ) ^ s‖ ≤ C / ‖(n : ℂ) ^ s‖ :=
        div_le_div_of_nonneg_right (h n) (norm_nonneg _)
    _ = C * ‖1 / (n : ℂ) ^ s‖ := by rw [norm_div, norm_one]; ring

end BandCollapse