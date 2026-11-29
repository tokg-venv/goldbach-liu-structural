import MellinInversion1
import Beta5

namespace BandCollapse

open MeasureTheory

/-- **(7.7), first line**, in the form Li--Liu use it:

  ∫_0^r u^(-1/2-s) (r-u)^(w-1) du = r^(w-1/2-s) B(1/2-s, w).

This is `beta_identity_third` with `z = 1/2 - w`: the exponent `-1/2-z` becomes `w-1`, and
`1/2-z` becomes `w`. -/
theorem beta_77_first {s w : ℂ} {r : ℝ} (hr : 0 < r) :
    (∫ u in (0 : ℝ)..r, (u : ℂ) ^ (-(1 / 2) - s) * ((r : ℂ) - u) ^ (w - 1))
      = (r : ℂ) ^ (w - 1 / 2 - s) * Complex.betaIntegral (1 / 2 - s) w := by
  have h := beta_identity_third (s := s) (z := 1 / 2 - w) (h := r) hr
  have h1 : (-(1 / 2) - (1 / 2 - w) : ℂ) = w - 1 := by ring
  have h2 : (-(s + (1 / 2 - w)) : ℂ) = w - 1 / 2 - s := by ring
  have h3 : (1 / 2 - (1 / 2 - w) : ℂ) = w := by ring
  simpa only [h1, h2, h3] using h

/-- **(7.7), second line**:

  ∫_0^∞ u^(-1/2-s) (u+r)^(w-1) du = r^(w-1/2-s) B(1/2-s, 1/2+s-w).

This is `beta_identity_first` with `z = 1/2 - w`. -/
theorem beta_77_second {s w : ℂ} {r : ℝ} (hr : 0 < r) :
    (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-(1 / 2) - s) * ((u : ℂ) + (r : ℂ)) ^ (w - 1))
      = (r : ℂ) ^ (w - 1 / 2 - s) * Complex.betaIntegral (1 / 2 - s) (1 / 2 + s - w) := by
  have h := beta_identity_first (s := s) (z := 1 / 2 - w) (h := r) hr
  have h1 : (-(1 / 2) - (1 / 2 - w) : ℂ) = w - 1 := by ring
  have h2a : (-(s + (1 / 2 - w)) : ℂ) = w - 1 / 2 - s := by ring
  have h2b : (-(1 / 2 + s - w) : ℂ) = w - 1 / 2 - s := by ring
  have h3 : (s + (1 / 2 - w) : ℂ) = 1 / 2 + s - w := by ring
  simpa only [h1, h2a, h2b, h3] using h

end BandCollapse
