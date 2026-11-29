import MellinModelC2

namespace BandCollapse

open MeasureTheory

/-- **The outer integral of the Ctilde0 computation is `mellin Phi (w-s)`.**

  ∫_{r>0} (r^(-1/2) Phi(r)) · r^(w-1/2-s) dr = mellin Phi (w-s).

The half-density `phi(r) = r^(-1/2) Phi(r)` combines with the Beta output `r^(w-1/2-s)` by
`cpow_halves` to give `Phi(r) r^(w-1-s)`, which is the `mellin` integrand at `w-s`. -/
theorem outer_eq_mellin {Φ : ℝ → ℂ} {s w : ℂ} :
    (∫ r in Set.Ioi (0 : ℝ),
        (((Real.sqrt r : ℝ) : ℂ)⁻¹ * Φ r) * (r : ℂ) ^ (w - 1 / 2 - s))
      = mellin Φ (w - s) := by
  rw [mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [smul_eq_mul]
  have h := cpow_halves hr s w
  rw [show (w - s) - 1 = w - 1 - s from by ring]
  calc (((Real.sqrt r : ℝ) : ℂ)⁻¹ * Φ r) * (r : ℂ) ^ (w - 1 / 2 - s)
      = Φ r * (((Real.sqrt r : ℝ) : ℂ)⁻¹ * (r : ℂ) ^ (w - 1 / 2 - s)) := by ring
    _ = Φ r * (r : ℂ) ^ (w - 1 - s) := by rw [h]
    _ = (r : ℂ) ^ (w - 1 - s) * Φ r := by ring

end BandCollapse
