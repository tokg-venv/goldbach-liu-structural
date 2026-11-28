import Rescale
import Mathlib

/-!
# Plancherel for functions, via the inner product

Mathlib's `MeasureTheory.Lp.inner_fourier_eq` says the `L^2` Fourier transform
preserves the inner product.  Writing the `L^2` inner product as an integral
(`MeasureTheory.L2.inner_def`) gives Plancherel in the integral form the
isometry (5.3) needs. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **Plancherel as an integral of inner products.** -/
theorem plancherel_inner_integral (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x : ℝ, inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x))
      = ∫ x : ℝ,
          inner ℂ
            (((𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x)
            (((𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x) := by
  rw [← MeasureTheory.L2.inner_def f f,
    ← MeasureTheory.L2.inner_def (𝓕 f) (𝓕 f), MeasureTheory.Lp.inner_fourier_eq]

end BandCollapse