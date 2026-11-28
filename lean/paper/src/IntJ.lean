import DBlock
import Mathlib

/-!
# Equation (eq:intJ): the translation step

The paper records that the model functional satisfies

    int J(k) dk = 0   for all f, g,

with no support separation and no GRH, and that this is what makes the pole
at `w = 1` removable.  The mechanism is that the two halves of `J` become the
same integral after the substitutions `v = u + k` and `v = k - u`.

This file records the translation invariance that both substitutions use:
shifting the argument does not change a Lebesgue integral on the line.  The
Fubini assembly that combines the two halves is *not* done, so eq. (intJ)
itself remains unproven here; the reason is recorded in the commit message.
-/

open MeasureTheory

namespace BandCollapse

/-- **Shifting the integration variable.**  For the additive Haar measure on
the line, `int k, g (u + k) = int v, g v`.  This is the substitution behind
both halves of eq. (intJ). -/
theorem integral_comp_add_left_eq_self (g : ℝ → ℝ) (u : ℝ) :
    ∫ k : ℝ, g (u + k) = ∫ v : ℝ, g v :=
  MeasureTheory.integral_add_left_eq_self g u

/-- The same for the reflected substitution `v = k - u`. -/
theorem integral_comp_sub_left_eq_self (g : ℝ → ℝ) (u : ℝ) :
    ∫ k : ℝ, g (k - u) = ∫ v : ℝ, g v := by
  have h := integral_comp_add_left_eq_self g (-u)
  simpa [sub_eq_add_neg, add_comm] using h

end BandCollapse
