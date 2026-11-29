import MellinPow7

namespace BandCollapse

open MeasureTheory

/-- **Pulling a `u`-dependent coefficient into the `t`-integral.** -/
theorem pull_inner {c : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {r : ℝ} :
    (∫ u in Set.Ioo (0 : ℝ) r, c u * ∫ t : ℝ, g t u)
      = ∫ u in Set.Ioo (0 : ℝ) r, ∫ t : ℝ, c u * g t u := by
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  exact (MeasureTheory.integral_const_mul (c u) (fun t => g t u)).symm

/-- **The `u`-integral of the Beta kernel times a constant `M`.** -/
theorem inner_beta_step {s w : ℂ} {r : ℝ} (hr : 0 < r) (M : ℂ) :
    (∫ u in Set.Ioo (0 : ℝ) r,
        ((((r - u : ℝ)) : ℂ) ^ (w - 1) * ((u : ℂ) ^ (-(1 / 2) - s))) * M)
      = M * ((r : ℂ) ^ (w - 1 / 2 - s) * Complex.betaIntegral (1 / 2 - s) w) := by
  rw [MeasureTheory.integral_mul_const]
  have hkey : (∫ u in Set.Ioo (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((u : ℂ) ^ (-(1 / 2) - s)))
      = (r : ℂ) ^ (w - 1 / 2 - s) * Complex.betaIntegral (1 / 2 - s) w := by
    rw [show (fun u : ℝ => (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((u : ℂ) ^ (-(1 / 2) - s)))
        = (fun u : ℝ => ((u : ℂ) ^ (-(1 / 2) - s)) * (((r - u : ℝ)) : ℂ) ^ (w - 1)) from by
      funext u
      ring]
    exact inner_beta_Ioo hr
  rw [hkey, mul_comm]

end BandCollapse
