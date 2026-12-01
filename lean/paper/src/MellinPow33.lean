import MellinPow32

namespace BandCollapse

open MeasureTheory

/-- Measurability of `v ↦ v^a (u+v)^b` on `(0,∞)` (continuous there). -/
theorem aestronglyMeasurable_rpow_mul_add_rpow {u a b : ℝ} (hu : 0 < u) :
    AEStronglyMeasurable (fun v : ℝ => v ^ a * (u + v) ^ b)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  refine (ContinuousOn.mul ?_ ?_).aestronglyMeasurable measurableSet_Ioi
  · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (Set.mem_Ioi.mp hx)))
  · exact (continuousOn_const.add continuousOn_id).rpow_const
      (fun x hx => Or.inl (by
        have hx' : (0 : ℝ) < x := Set.mem_Ioi.mp hx
        intro hzero
        simp only [Pi.add_apply, id_eq] at hzero
        linarith))

/-- **Integrability of `v ↦ v^a (u+v)^b` on `(0,∞)`**, for `u > 0`, `-1 < a`, `b ≤ 0` and
`a + b < -1` (the convergence condition of the `(v,t)` exchange). -/
theorem integrableOn_rpow_mul_add_rpow {u a b : ℝ} (hu : 0 < u) (ha : -1 < a) (hb : b ≤ 0)
    (hab : a + b < -1) :
    IntegrableOn (fun v : ℝ => v ^ a * (u + v) ^ b) (Set.Ioi 0) (volume : Measure ℝ) := by
  have hrpow : IntegrableOn (fun v : ℝ => v ^ a) (Set.Ioo (0 : ℝ) 1) (volume : Measure ℝ) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr ha
  have hrpowIoi : IntegrableOn (fun v : ℝ => v ^ (a + b)) (Set.Ioi (1 : ℝ))
      (volume : Measure ℝ) :=
    integrableOn_Ioi_rpow_of_lt hab (by norm_num)
  have hae0 : ∀ᵐ v : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))), 0 < v := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv using hv
  have hae1 : ∀ᵐ v : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))), v ≠ 1 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    have h : ∀ᵐ v : ℝ ∂(volume : Measure ℝ), v ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    exact h.mono (fun v hv _ => hv)
  -- piece 1: v < 1
  have hind1 : Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun v : ℝ => u ^ b * v ^ a))
      (volume : Measure ℝ) :=
    MeasureTheory.integrable_indicator_iff measurableSet_Ioo |>.mpr (hrpow.const_mul (u ^ b))
  have hg1 : Integrable (fun v : ℝ => if v < 1 then u ^ b * v ^ a else 0)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    refine (hind1.mono_measure MeasureTheory.Measure.restrict_le_self).congr ?_
    filter_upwards [hae0] with v hv
    have hv0 : (0 : ℝ) < v := hv
    by_cases hlt : v < 1
    · rw [Set.indicator_of_mem (show v ∈ Set.Ioo (0 : ℝ) 1 from ⟨hv0, hlt⟩), ite_eq_left hlt]
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioo]; exact fun h => hlt h.2),
        ite_eq_right hlt]
  -- piece 2: 1 < v
  have hind2 : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun v : ℝ => v ^ (a + b)))
      (volume : Measure ℝ) :=
    MeasureTheory.integrable_indicator_iff measurableSet_Ioi |>.mpr hrpowIoi
  have hg2 : Integrable (fun v : ℝ => if 1 < v then v ^ (a + b) else 0)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    refine (hind2.mono_measure MeasureTheory.Measure.restrict_le_self).congr ?_
    filter_upwards with v
    by_cases hlt : 1 < v
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hlt), ite_eq_left hlt]
    · rw [Set.indicator_of_notMem (by simpa using hlt), ite_eq_right hlt]
  have hg : Integrable (fun v : ℝ => (if v < 1 then u ^ b * v ^ a else 0)
      + (if 1 < v then v ^ (a + b) else 0))
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := hg1.add hg2
  refine hg.mono' (aestronglyMeasurable_rpow_mul_add_rpow (u := u) hu) ?_
  filter_upwards [hae0, hae1] with v hv hvne
  have hv0 : (0 : ℝ) < v := hv
  have hva : (0 : ℝ) ≤ v ^ a := Real.rpow_nonneg hv0.le _
  have hnorm : ‖v ^ a * (u + v) ^ b‖ = v ^ a * (u + v) ^ b := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hva (Real.rpow_nonneg (by linarith) _))]
  rw [hnorm]
  by_cases hlt : v < 1
  · have hgt : ¬ (1 : ℝ) < v := by linarith
    rw [ite_eq_left hlt, ite_eq_right hgt, add_zero]
    calc v ^ a * (u + v) ^ b ≤ v ^ a * u ^ b := by
          refine mul_le_mul_of_nonneg_left ?_ hva
          exact Real.rpow_le_rpow_of_nonpos hu (by linarith : u ≤ u + v) hb
      _ = u ^ b * v ^ a := by ring
  · have hge : (1 : ℝ) ≤ v := by linarith
    have hgt : (1 : ℝ) < v := lt_of_le_of_ne hge (Ne.symm hvne)
    rw [ite_eq_right hlt, ite_eq_left hgt, zero_add]
    calc v ^ a * (u + v) ^ b ≤ v ^ a * v ^ b := by
          refine mul_le_mul_of_nonneg_left ?_ hva
          exact Real.rpow_le_rpow_of_nonpos hv0 (by linarith : v ≤ u + v) hb
      _ = v ^ (a + b) := (Real.rpow_add hv0 a b).symm

end BandCollapse
