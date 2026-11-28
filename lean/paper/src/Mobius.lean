import Mathlib

/-!
# The Moebius substitution `x = h t / (1 - t)`

Li--Liu prove the first two Beta identities of (4.2) by the substitution
`x = ht/(1-t)`, which carries `(0,1)` onto `(0, inf)`.  The relevant
change-of-variables formula is Mathlib's
`integral_image_eq_integral_abs_deriv_smul`
(MeasureTheory/Function/JacobianOneDim.lean), which applies to any measurable
set with an injective differentiable map -- so the Moebius substitution fits
it, unlike the `Ioi` version, whose hypothesis `Tendsto f atTop atTop` fails
for a map out of `(0,1)`.

This file proves the injectivity that the formula needs.  The surjectivity
onto `(0, inf)` was attempted and did not close; it is elementary but the
algebraic normalisation fought for a whole round, so it is left for the next
attempt rather than patched. -/

namespace BandCollapse

/-- **The Moebius map is injective on `(0,1)`.** -/
theorem mobius_injOn {h : ℝ} (hh : 0 < h) :
    Set.InjOn (fun t : ℝ => h * t / (1 - t)) (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have ha1 : (0:ℝ) < 1 - a := by linarith [ha.2]
  have hb1 : (0:ℝ) < 1 - b := by linarith [hb.2]
  field_simp at hab
  nlinarith

end BandCollapse