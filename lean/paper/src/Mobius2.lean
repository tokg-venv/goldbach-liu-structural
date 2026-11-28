import Mobius
import Mathlib

/-!
# Change of variables by the Moebius substitution

Wiring `mobius_injOn`, `mobius_image_Ioo` and the derivative of the Moebius
map into Mathlib's `integral_image_eq_integral_abs_deriv_smul` gives the
substitution

    int_{x>0} g x dx = int_{0<t<1} (h/(1-t)^2) * g (h t/(1-t)) dt,

which is the reduction Li--Liu use to derive the first two Beta identities of
(4.2) from the Beta integral. -/

open MeasureTheory

namespace BandCollapse

/-- **Derivative of the Moebius map.** -/
theorem hasDerivAt_mobius {h t : ℝ} (hne : (1 : ℝ) - t ≠ 0) :
    HasDerivAt (fun t : ℝ => h * t / (1 - t)) (h / (1 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => h * t) h t := by
    simpa using (hasDerivAt_id t).const_mul h
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h3 := h1.div h2 hne
  convert h3 using 1
  field_simp
  ring

/-- **The Moebius change of variables.** -/
theorem integral_Ioi_eq_mobius {h : ℝ} (hh : 0 < h) (g : ℝ → ℂ) :
    ∫ x in Set.Ioi (0:ℝ), g x
      = ∫ t in Set.Ioo (0:ℝ) 1, ((h / (1 - t) ^ 2 : ℝ) : ℂ) * g (h * t / (1 - t)) := by
  have hderiv : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => h * t / (1 - t)) (h / (1 - t) ^ 2)
        (Set.Ioo (0:ℝ) 1) t := by
    intro t ht
    have hne : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact (hasDerivAt_mobius hne).hasDerivWithinAt
  rw [← mobius_image_Ioo hh]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv (mobius_injOn hh) g]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have hpos : (0:ℝ) < 1 - t := by linarith [ht.2]
  have habs : |h / (1 - t) ^ 2| = h / (1 - t) ^ 2 := by
    apply abs_of_pos
    positivity
  rw [habs]
  rfl

end BandCollapse