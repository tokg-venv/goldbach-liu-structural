import MellinBound

namespace BandCollapse

open MeasureTheory

/-- **`z ↦ x^(z-1)` is continuous for fixed `x ≠ 0`.**  First brick of the continuity of
`mellin Φ` in `z`, which is what makes `t ↦ mellin Φ (η + i t)` measurable and hence the
(7.8) contour integral well posed. -/
theorem continuous_cpow_kernel {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun z : ℂ => (x : ℂ) ^ (z - 1)) :=
  (continuous_id.sub continuous_const).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hx))

/-- **`z ↦ x^(z-1) · Φ x` is continuous for fixed `x`.** -/
theorem continuous_cpow_kernel_mul {Φ : ℝ → ℂ} {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun z : ℂ => (x : ℂ) ^ (z - 1) * Φ x) :=
  (continuous_cpow_kernel hx).mul continuous_const

end BandCollapse
