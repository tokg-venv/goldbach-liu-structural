import Mathlib

/-!
# The Moebius substitution `x = h t / (1 - t)`

Li--Liu prove the first two Beta identities of (4.2) by the substitution
`x = ht/(1-t)`, which carries `(0,1)` onto `(0, inf)`.  The relevant
change-of-variables formula is Mathlib's
`integral_image_eq_integral_abs_deriv_smul`
(MeasureTheory/Function/JacobianOneDim.lean), which applies to any measurable
set with an injective differentiable map -- so the Moebius substitution fits
it, unlike the `Ioi` version, whose hypothesis `Tendsto f atTop atTop` cannot
hold for a map out of `(0,1)`.

This file proves the two set-theoretic facts that formula needs: injectivity
and the image being `(0, inf)`. -/

namespace BandCollapse

/-- **The Moebius map is injective on `(0,1)`.** -/
theorem mobius_injOn {h : ℝ} (hh : 0 < h) :
    Set.InjOn (fun t : ℝ => h * t / (1 - t)) (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have ha1 : (0:ℝ) < 1 - a := by linarith [ha.2]
  have hb1 : (0:ℝ) < 1 - b := by linarith [hb.2]
  field_simp at hab
  nlinarith

/-- **The Moebius map carries `(0,1)` onto `(0, inf)`.** -/
theorem mobius_image_Ioo {h : ℝ} (hh : 0 < h) :
    (fun t : ℝ => h * t / (1 - t)) '' Set.Ioo (0:ℝ) 1 = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : (0:ℝ) < 1 - t := by linarith [ht.2]
    exact div_pos (mul_pos hh ht.1) h1
  · intro hx
    have hx' : (0:ℝ) < x := hx
    have hpos : (0:ℝ) < h + x := by linarith
    refine ⟨x / (h + x), ⟨div_pos hx' hpos, ?_⟩, ?_⟩
    · rw [div_lt_one hpos]
      linarith
    · show h * (x / (h + x)) / (1 - x / (h + x)) = x
      have hne : h + x ≠ 0 := ne_of_gt hpos
      have hA : h ≠ 0 := ne_of_gt hh
      have h1 : (1 : ℝ) - x / (h + x) = h / (h + x) := by
        field_simp
        ring
      rw [h1]
      field_simp

end BandCollapse