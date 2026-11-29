import MellinJoint2

namespace BandCollapse

open MeasureTheory

/-- **The translated `t`-weight `C/(1+(t-β)²)` is integrable on the line.** -/
theorem integrable_inv_one_add_sub_sq (C β : ℝ) :
    Integrable (fun t : ℝ => C / (1 + (t - β) ^ 2)) := by
  have hbase : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hshift : Integrable (fun t : ℝ => (1 + (t - β) ^ 2)⁻¹) := by
    simpa using hbase.comp_sub_right β
  have hmul := hshift.const_mul C
  simpa only [div_eq_mul_inv] using hmul

/-- **The `x`-weight `C/(1+x²)` is integrable against `volume.restrict (0,∞)`.** -/
theorem integrable_inv_one_add_sq_restrict (C : ℝ) :
    Integrable (fun x : ℝ => C / (1 + x ^ 2)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hbase : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hmul : Integrable (fun x : ℝ => C / (1 + x ^ 2)) := by
    have := hbase.const_mul C
    simpa only [div_eq_mul_inv] using this
  exact hmul.mono_measure MeasureTheory.Measure.restrict_le_self

end BandCollapse
