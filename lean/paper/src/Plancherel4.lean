import Schwartz3
import Plancherel3
import Mathlib

/-!
# Plancherel for Schwartz functions

Combining `plancherel_real` with `SchwartzMap.toLp_fourier_eq` and the almost
everywhere equality between a Schwartz function and its `L^2` class gives
Plancherel for Schwartz functions:

  int_x ||f x||^2 = int_xi ||(F f) xi||^2.

This is the form the definability bridge for (5.3) needs, because the
pointwise Fourier transform of a Schwartz function is what `U_H` on a vertical
line reduces to. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **Plancherel for Schwartz functions.** -/
theorem plancherel_schwartz (f : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2) = ∫ ξ : ℝ, ‖(𝓕 f) ξ‖ ^ 2 := by
  have h := plancherel_real (f.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq] at h
  have h1 : (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2)
      = ∫ x : ℝ, ‖((f.toLp 2) : ℝ → ℂ) x‖ ^ 2 := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp f 2] with x hx
    rw [hx]
  have h2 : (∫ x : ℝ, ‖((f.toLp 2) : ℝ → ℂ) x‖ ^ 2)
      = ∫ x : ℝ, ‖(𝓕 f) x‖ ^ 2 := by
    rw [h]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 f) 2] with x hx
    rw [hx]
  rw [h1, h2]

end BandCollapse