import MellinModelC3
import MellinInversion2

namespace BandCollapse

open MeasureTheory

/-- **The inner Beta integral of the Ctilde0 computation**, in the exact shape produced by
`inner_substC` (with the subtraction inside the coercion):

  ∫_0^r u^(-1/2-s) (r-u)^(w-1) du = r^(w-1/2-s) B(1/2-s, w).

This is `beta_77_first` after pushing the coercion through the subtraction
(`↑(r-u) = ↑r - ↑u`). -/
theorem inner_beta {s w : ℂ} {r : ℝ} (hr : 0 < r) :
    (∫ u in (0 : ℝ)..r, (u : ℂ) ^ (-(1 / 2) - s) * (((r - u : ℝ)) : ℂ) ^ (w - 1))
      = (r : ℂ) ^ (w - 1 / 2 - s) * Complex.betaIntegral (1 / 2 - s) w := by
  have hcast : ∀ u : ℝ, (((r - u : ℝ)) : ℂ) = (r : ℂ) - (u : ℂ) := by
    intro u
    push_cast
    ring
  simp only [hcast]
  exact beta_77_first hr

end BandCollapse
