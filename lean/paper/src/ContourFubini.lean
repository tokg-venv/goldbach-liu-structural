import ContourAssembly

namespace BandCollapse

open MeasureTheory

/-- **Swap the contour integral with a half-line integral.**

This is the first of the exchanges that (7.8) needs: the contour `s = η + i t` runs over an
interval in `t`, while each `mellin` factor is itself an integral over `x ∈ (0,∞)`.  Bring the
interval integral to a set integral over `Ioc a b` and apply Fubini.

The hypothesis is joint integrability over `(Ioc a b) × (Ioi 0)`; in the application it comes
from two applications of `norm_mellin_le_combined` and the boundedness of `K_-`. -/
theorem contour_swap_integral {F : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ))))) :
    (∫ t in a..b, ∫ x in Set.Ioi (0 : ℝ), F t x)
      = ∫ x in Set.Ioi (0 : ℝ), ∫ t in a..b, F t x := by
  have hL : (∫ t in a..b, ∫ x in Set.Ioi (0 : ℝ), F t x)
      = ∫ t in Set.Ioc a b, ∫ x in Set.Ioi (0 : ℝ), F t x := by
    rw [intervalIntegral.integral_of_le hab]
  have hR : (∫ x in Set.Ioi (0 : ℝ), ∫ t in a..b, F t x)
      = ∫ x in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc a b, F t x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    exact intervalIntegral.integral_of_le hab
  rw [hL, hR]
  exact MeasureTheory.integral_integral_swap h

/-- **The same exchange in the other order**, for the second Mellin factor. -/
theorem contour_swap_integral' {F : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ))))) :
    (∫ x in Set.Ioi (0 : ℝ), ∫ t in a..b, F t x)
      = ∫ t in a..b, ∫ x in Set.Ioi (0 : ℝ), F t x := by
  have hL : (∫ t in a..b, ∫ x in Set.Ioi (0 : ℝ), F t x)
      = ∫ t in Set.Ioc a b, ∫ x in Set.Ioi (0 : ℝ), F t x := by
    rw [intervalIntegral.integral_of_le hab]
  have hR : (∫ x in Set.Ioi (0 : ℝ), ∫ t in a..b, F t x)
      = ∫ x in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc a b, F t x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    exact intervalIntegral.integral_of_le hab
  rw [hL, hR]
  exact (MeasureTheory.integral_integral_swap h).symm

end BandCollapse
