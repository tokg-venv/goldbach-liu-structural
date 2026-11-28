import Weight
import Mathlib

/-!
# Plancherel in real form

The complex-valued form of Plancherel (`Plancherel2.plancherel_integral`)
implies the real-valued one: both sides are integrals of `ofReal` of a
nonnegative real function, and `ofReal` is injective. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **Plancherel, real form.** -/
theorem plancherel_real (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2)
      = ∫ x : ℝ,
          ‖((𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2 := by
  have h := plancherel_integral f
  have h1 : ∀ g : ℝ → ℝ,
      (∫ x : ℝ, ((g x : ℝ) : ℂ)) = ((∫ x : ℝ, g x : ℝ) : ℂ) := by
    intro g
    exact integral_ofReal
  have hp : ∀ x : ℝ, (0:ℝ) ≤ ‖(f : ℝ → ℂ) x‖ ^ 2 := fun x => sq_nonneg _
  have hq : ∀ x : ℝ, (0:ℝ) ≤ ‖((𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2 :=
    fun x => sq_nonneg _
  rw [h1 (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2),
    h1 (fun x => ‖((𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2)] at h
  exact Complex.ofReal_injective h

end BandCollapse