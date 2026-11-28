import Mathlib

/-!
# The band-limit hypothesis

Every theorem in the note assumes that the test element `h` on the contour
has `t`-frequency support in `[-Xi, Xi]`.  That hypothesis is stated here as
a predicate on the contour space: the `L^2` Fourier transform of `h`
vanishes outside the interval.

Mathlib provides the `L^2` Fourier transform as a linear isometry equivalence
(`MeasureTheory.Lp.fourierTransformₗᵢ`, with notation `𝓕`), so the hypothesis
is expressible without any Hardy-space theory.  This is the one genuinely
analytic hypothesis of the paper that can be stated today. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **Band-limited to `[-Xi, Xi]`.**  The `L^2` Fourier transform vanishes
outside the interval. -/
def BandLimited (Xi : ℝ) (h : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ), Xi < |ξ| → (𝓕 h) ξ = 0

/-- The zero element is band-limited to every interval. -/
theorem bandLimited_zero (Xi : ℝ) :
    BandLimited Xi (0 : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) := by
  unfold BandLimited
  filter_upwards with ξ hξ
  simp

/-- **Monotonicity in the band.**  Widening the interval preserves the
property; this is the form the paper uses when it compares `Xi` with
`log (N/2)` and with `log N`. -/
theorem bandLimited_mono {Xi Xi' : ℝ} (hle : Xi ≤ Xi')
    {u : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)} (hu : BandLimited Xi u) :
    BandLimited Xi' u := by
  unfold BandLimited at *
  filter_upwards [hu] with ξ hξ
  intro hlt
  exact hξ (by linarith)

/-- **Closure under scalar multiplication**, in the form the quadratic form
needs. -/
theorem bandLimited_smul (Xi : ℝ) (c : ℂ)
    {u : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)} (hu : BandLimited Xi u) :
    BandLimited Xi (c • u) := by
  unfold BandLimited at *
  filter_upwards [hu, MeasureTheory.Lp.coeFn_smul c (𝓕 u)] with ξ hξ hsmul
  intro hlt
  rw [show ((𝓕 (c • u)) : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
        = c • (𝓕 u) from FourierSMul.fourier_smul c u]
  rw [hsmul, Pi.smul_apply, hξ hlt, smul_zero]

end BandCollapse
