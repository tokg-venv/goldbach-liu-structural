import MellinModel2

namespace BandCollapse

open MeasureTheory

/-- **Fubini on the triangle `0 < y < r`.**

  ∫_{y>0} ∫_{r>y} F y r = ∫_{r>0} ∫_{0<y<=r} F y r

The two regions differ only on the diagonal `y = r`, a null set in each fibre, so the identity
holds as soon as `(y,r) ↦ F y r` is integrable on the triangle.  This is the step that converts
the double integral defining `Ctilde0` into the shape where the Beta integral (7.7) acts on the
inner `y`-variable. -/
theorem integral_Ioi_integral_Ioi_eq {F : ℝ → ℝ → ℂ}
    (hint : Integrable (fun p : ℝ × ℝ => if 0 < p.1 ∧ p.1 < p.2 then F p.1 p.2 else 0)
      (volume.prod volume)) :
    (∫ y in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi y, F y r)
      = ∫ r in Set.Ioi (0 : ℝ), ∫ y in Set.Ioc (0 : ℝ) r, F y r := by
  set G : ℝ → ℝ → ℂ := fun y r => if 0 < y ∧ y < r then F y r else 0 with hG
  have hGG : Function.uncurry G
      = fun p : ℝ × ℝ => if 0 < p.1 ∧ p.1 < p.2 then F p.1 p.2 else 0 := by
    funext p
    simp [hG, Function.uncurry]
  have hintG : Integrable (Function.uncurry G) (volume.prod volume) := by
    rw [hGG]
    exact hint
  have hswap := MeasureTheory.integral_integral_swap hintG
  have hL : (∫ y in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi y, F y r)
      = ∫ y, ∫ r, G y r := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr : y < r
      · simp [hG, hy, hr]
      · simp [hG, hy, hr]
    · rw [Set.indicator_of_notMem (by simpa using hy)]
      have hz : ∀ r, G y r = 0 := by
        intro r
        simp [hG, hy]
      simp only [hz, integral_zero]
  have hR : (∫ r in Set.Ioi (0 : ℝ), ∫ y in Set.Ioc (0 : ℝ) r, F y r)
      = ∫ r, ∫ y, G y r := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ y : ℝ, y ≠ r := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with y hy
      by_cases hy1 : 0 < y
      · by_cases hy2 : y < r
        · have hmem : y ∈ Set.Ioc (0 : ℝ) r := ⟨hy1, hy2.le⟩
          have hGt : G y r = F y r := by simp [hG, hy1, hy2]
          rw [hGt, Set.indicator_of_mem hmem]
        · have hnotG : ¬(0 < y ∧ y < r) := fun hh => hy2 hh.2
          have hnot : y ∉ Set.Ioc (0 : ℝ) r := by
            intro h
            exact hy2 (lt_of_le_of_ne h.2 hy)
          rw [show G y r = 0 by simp [hG, hnotG], Set.indicator_of_notMem hnot]
      · have hnotG : ¬(0 < y ∧ y < r) := fun hh => hy1 hh.1
        have hnot : y ∉ Set.Ioc (0 : ℝ) r := fun h => hy1 h.1
        rw [show G y r = 0 by simp [hG, hnotG], Set.indicator_of_notMem hnot]
    · rw [Set.indicator_of_notMem (by simpa using hr)]
      have hz : ∀ y, G y r = 0 := by
        intro y
        have hnotG : ¬(0 < y ∧ y < r) := by
          intro h
          exact hr (lt_trans h.1 h.2)
        simp [hG, hnotG]
      simp only [hz, integral_zero]
  rw [hL, hR]
  exact hswap

end BandCollapse
