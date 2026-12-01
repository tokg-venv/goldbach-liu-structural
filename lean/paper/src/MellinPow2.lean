import MellinPow

namespace BandCollapse

open MeasureTheory

/-- **Mixed power, left half.**  On `Ioc 0 (1/2)` the factor `(1-t)^a` is bounded, so the
integrand is dominated by `C * t^b`, which is integrable because `b > -1`. -/
theorem mixed_left {a b : ℝ} (_ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (fun t : ℝ => t ^ b * (1 - t) ^ a) (Set.Ioc (0 : ℝ) (1 / 2)) := by
  set C₁ : ℝ := max 1 ((1 / 2 : ℝ) ^ a) with hC₁
  have hbase : Integrable (fun t : ℝ => t ^ b) (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))) :=
    integrableOn_rpow_Ioc hb (by norm_num)
  have hdom : Integrable (fun t : ℝ => C₁ * t ^ b)
      (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))) := hbase.const_mul C₁
  have hcont : ContinuousOn (fun t : ℝ => t ^ b * (1 - t) ^ a) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ b) (Set.Ioc (0 : ℝ) (1 / 2)) := fun t ht =>
      (Real.continuousAt_rpow_const t b (Or.inl (ne_of_gt ht.1))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Set.Ioc (0 : ℝ) (1 / 2)) := by
      refine ContinuousOn.rpow ?_ continuousOn_const ?_
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro t ht
        exact Or.inl (by linarith [ht.2])
    exact h1.mul h2
  refine MeasureTheory.Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with t ht
  have ht0 : (0 : ℝ) < t := ht.1
  have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
  have htb : (0 : ℝ) ≤ t ^ b := (Real.rpow_pos_of_pos ht0 b).le
  have hpow : (1 - t) ^ a ≤ C₁ := by
    by_cases ha0 : 0 ≤ a
    · refine le_trans ?_ (le_max_left _ _)
      have hle : (1 - t) ^ a ≤ (1 : ℝ) ^ a := Real.rpow_le_rpow h1t.le (by linarith) ha0
      rw [Real.one_rpow] at hle
      exact hle
    · push Not at ha0
      refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [ht.2]) ha0.le
  have hnn : (0 : ℝ) ≤ t ^ b * (1 - t) ^ a :=
    mul_nonneg htb (Real.rpow_nonneg h1t.le a)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc t ^ b * (1 - t) ^ a ≤ t ^ b * C₁ := mul_le_mul_of_nonneg_left hpow htb
    _ = C₁ * t ^ b := by ring

/-- **Mixed power, right half.**  On `Ioo (1/2) 1` the factor `t^b` is bounded and `(1-t)^a`
is integrable by reflection. -/
theorem mixed_right {a b : ℝ} (ha : -1 < a) (_hb : -1 < b) :
    IntegrableOn (fun t : ℝ => t ^ b * (1 - t) ^ a) (Set.Ioo (1 / 2 : ℝ) 1) := by
  set C₂ : ℝ := max 1 ((1 / 2 : ℝ) ^ b) with hC₂
  have hbase : Integrable (fun t : ℝ => (1 - t) ^ a)
      (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) := integrableOn_one_sub_rpow ha
  have hdom : Integrable (fun t : ℝ => C₂ * (1 - t) ^ a)
      (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) := hbase.const_mul C₂
  have hcont : ContinuousOn (fun t : ℝ => t ^ b * (1 - t) ^ a) (Set.Ioo (1 / 2 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ b) (Set.Ioo (1 / 2 : ℝ) 1) := fun t ht =>
      (Real.continuousAt_rpow_const t b
        (Or.inl (ne_of_gt (lt_trans (by norm_num) ht.1)))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Set.Ioo (1 / 2 : ℝ) 1) := by
      refine ContinuousOn.rpow ?_ continuousOn_const ?_
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro t ht
        exact Or.inl (by linarith [ht.2])
    exact h1.mul h2
  refine MeasureTheory.Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with t ht
  have ht1 : (1 / 2 : ℝ) < t := ht.1
  have htpos : (0 : ℝ) < t := lt_trans (by norm_num) ht1
  have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
  have hpow : t ^ b ≤ C₂ := by
    by_cases hb0 : 0 ≤ b
    · refine le_trans ?_ (le_max_left _ _)
      have hle : t ^ b ≤ (1 : ℝ) ^ b := Real.rpow_le_rpow htpos.le (by linarith [ht.2]) hb0
      rw [Real.one_rpow] at hle
      exact hle
    · push Not at hb0
      refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) ht1.le hb0.le
  have hnn : (0 : ℝ) ≤ t ^ b * (1 - t) ^ a :=
    mul_nonneg (Real.rpow_pos_of_pos htpos b).le (Real.rpow_nonneg h1t.le a)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc t ^ b * (1 - t) ^ a ≤ C₂ * (1 - t) ^ a :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg h1t.le a)

/-- **Mixed-power integrability on the unit interval** (assembled from the two halves). -/
theorem integrableOn_rpow_mul_one_sub_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (fun t : ℝ => t ^ b * (1 - t) ^ a) (Set.Ioo (0 : ℝ) 1) := by
  have hset : Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : t ≤ 1 / 2
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨not_le.mp hle, h2⟩
  rw [← hset]
  exact (mixed_left ha hb).union (mixed_right ha hb)

end BandCollapse
