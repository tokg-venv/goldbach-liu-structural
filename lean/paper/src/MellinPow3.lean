import MellinPow2

namespace BandCollapse

open MeasureTheory

/-- **`(r-u)^a` is integrable on `Ioo (r/2) r`** for `a > -1`, by the reflection `u -> r-u`. -/
theorem integrableOn_sub_rpow {a : ℝ} (ha : -1 < a) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => (r - u) ^ a) (Set.Ioo (r / 2) r) := by
  have hpow : IntegrableOn (fun s : ℝ => s ^ a) (Set.Ioo (0 : ℝ) (r / 2)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by linarith)).mpr ha
  have himg : (fun u : ℝ => r - u) '' Set.Ioo (r / 2) r = Set.Ioo (0 : ℝ) (r / 2) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨r - s, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ x ∈ Set.Ioo (r / 2) r,
      HasDerivWithinAt (fun u : ℝ => r - u) (-1) (Set.Ioo (r / 2) r) x := by
    intro x hx
    have hd : HasDerivAt (fun u : ℝ => r - u) (-1) x :=
      (hasDerivAt_id (x := x)).const_sub r
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => r - u) (Set.Ioo (r / 2) r) := by
    intro x _ y _ h
    linarith
  have hmain := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Set.Ioo (r / 2) r) (f := fun u : ℝ => r - u) (f' := fun _ => -1)
    measurableSet_Ioo hderiv hinj (fun s => s ^ a)).mp (by rwa [himg])
  simpa only [abs_neg, abs_one, one_smul] using hmain

/-- **Left half** of the mixed-power bound on `Ioo 0 r`: on `Ioc 0 (r/2)` the factor
`(r-u)^a` is bounded. -/
theorem mixed_r_left {a b : ℝ} (_ha : -1 < a) (hb : -1 < b) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => (r - u) ^ a * u ^ b) (Set.Ioc (0 : ℝ) (r / 2)) := by
  set C₁ : ℝ := max (r ^ a) ((r / 2 : ℝ) ^ a) with hC₁
  have hbase : Integrable (fun u : ℝ => u ^ b) (volume.restrict (Set.Ioc (0 : ℝ) (r / 2))) :=
    integrableOn_rpow_Ioc hb (by linarith)
  have hdom : Integrable (fun u : ℝ => C₁ * u ^ b)
      (volume.restrict (Set.Ioc (0 : ℝ) (r / 2))) := hbase.const_mul C₁
  have hcont : ContinuousOn (fun u : ℝ => (r - u) ^ a * u ^ b) (Set.Ioc (0 : ℝ) (r / 2)) := by
    have h1 : ContinuousOn (fun u : ℝ => (r - u) ^ a) (Set.Ioc (0 : ℝ) (r / 2)) := by
      refine ContinuousOn.rpow ?_ continuousOn_const ?_
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro u hu
        exact Or.inl (by linarith [hu.2])
    have h2 : ContinuousOn (fun u : ℝ => u ^ b) (Set.Ioc (0 : ℝ) (r / 2)) := fun u hu =>
      (Real.continuousAt_rpow_const u b (Or.inl (ne_of_gt hu.1))).continuousWithinAt
    exact h1.mul h2
  refine MeasureTheory.Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with u hu
  have hu0 : (0 : ℝ) < u := hu.1
  have hru : (0 : ℝ) < r - u := by linarith [hu.2]
  have hub : (0 : ℝ) ≤ u ^ b := (Real.rpow_pos_of_pos hu0 b).le
  have hpow : (r - u) ^ a ≤ C₁ := by
    by_cases ha0 : 0 ≤ a
    · refine le_trans ?_ (le_max_left _ _)
      exact Real.rpow_le_rpow hru.le (by linarith [hu.1]) ha0
    · push Not at ha0
      refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.2]) ha0.le
  have hnn : (0 : ℝ) ≤ (r - u) ^ a * u ^ b :=
    mul_nonneg (Real.rpow_nonneg hru.le a) hub
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc (r - u) ^ a * u ^ b ≤ C₁ * u ^ b := mul_le_mul_of_nonneg_right hpow hub

/-- **Right half**: on `Ioo (r/2) r` the factor `u^b` is bounded. -/
theorem mixed_r_right {a b : ℝ} (ha : -1 < a) (_hb : -1 < b) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => (r - u) ^ a * u ^ b) (Set.Ioo (r / 2) r) := by
  set C₂ : ℝ := max (r ^ b) ((r / 2 : ℝ) ^ b) with hC₂
  have hbase : Integrable (fun u : ℝ => (r - u) ^ a) (volume.restrict (Set.Ioo (r / 2) r)) :=
    integrableOn_sub_rpow ha hr
  have hdom : Integrable (fun u : ℝ => C₂ * (r - u) ^ a)
      (volume.restrict (Set.Ioo (r / 2) r)) := hbase.const_mul C₂
  have hcont : ContinuousOn (fun u : ℝ => (r - u) ^ a * u ^ b) (Set.Ioo (r / 2) r) := by
    have h1 : ContinuousOn (fun u : ℝ => (r - u) ^ a) (Set.Ioo (r / 2) r) := by
      refine ContinuousOn.rpow ?_ continuousOn_const ?_
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro u hu
        exact Or.inl (by linarith [hu.2])
    have h2 : ContinuousOn (fun u : ℝ => u ^ b) (Set.Ioo (r / 2) r) := fun u hu =>
      (Real.continuousAt_rpow_const u b
        (Or.inl (ne_of_gt (lt_trans (by linarith) hu.1)))).continuousWithinAt
    exact h1.mul h2
  refine MeasureTheory.Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with u hu
  have hu1 : r / 2 < u := hu.1
  have hu0 : (0 : ℝ) < u := lt_trans (by linarith) hu1
  have hru : (0 : ℝ) < r - u := by linarith [hu.2]
  have hub : (0 : ℝ) ≤ u ^ b := (Real.rpow_pos_of_pos hu0 b).le
  have hpow : u ^ b ≤ C₂ := by
    by_cases hb0 : 0 ≤ b
    · refine le_trans ?_ (le_max_left _ _)
      exact Real.rpow_le_rpow hu0.le (by linarith [hu.2]) hb0
    · push Not at hb0
      refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hu1.le hb0.le
  have hnn : (0 : ℝ) ≤ (r - u) ^ a * u ^ b :=
    mul_nonneg (Real.rpow_nonneg hru.le a) hub
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc (r - u) ^ a * u ^ b ≤ (r - u) ^ a * C₂ :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hru.le a)
    _ = C₂ * (r - u) ^ a := by ring

/-- **Mixed-power integrability on `Ioo 0 r`.** -/
theorem integrableOn_rpow_mul_sub_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => (r - u) ^ a * u ^ b) (Set.Ioo (0 : ℝ) r) := by
  have hset : Set.Ioc (0 : ℝ) (r / 2) ∪ Set.Ioo (r / 2) r = Set.Ioo (0 : ℝ) r := by
    ext u
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : u ≤ r / 2
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨not_le.mp hle, h2⟩
  have h := (mixed_r_left ha hb hr).union (mixed_r_right ha hb hr)
  rw [hset] at h
  exact h

end BandCollapse
