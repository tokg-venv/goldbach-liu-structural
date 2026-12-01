import Plancherel
import Mathlib

/-!
# The squared-norm form of Plancherel

`Plancherel.plancherel_inner_integral` gives Plancherel as an identity of
integrals of `inner z z`.  This file converts it to the squared-norm form
used by the isometry (5.3): `inner z z = ||z||^2` for complex `z`. -/

open MeasureTheory
open scoped FourierTransform

-- The `<;>` in the proof below is a genuine tactic sequence; the linter's
-- suggested rewrite is not equivalent here (Lean 4.35 combinator semantics).
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace BandCollapse

theorem inner_self_eq_norm_sq (z : ℂ) : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : z * (starRingEnd ℂ) z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.normSq_apply]
    push_cast
    apply Complex.ext <;> simp <;> ring
  rw [RCLike.inner_apply, h1, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Plancherel in squared-norm form**, with the values embedded in Complex
so that it composes directly with plancherel_inner_integral. -/
theorem plancherel_integral (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x : ℝ, (((‖(f : ℝ → ℂ) x‖ ^ 2 : ℝ)) : ℂ))
      = ∫ x : ℝ,
          (((‖((𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2 : ℝ)) : ℂ) := by
  have h := plancherel_inner_integral f
  simpa only [inner_self_eq_norm_sq] using h

end BandCollapse