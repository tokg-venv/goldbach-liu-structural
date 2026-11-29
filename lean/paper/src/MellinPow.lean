import MellinModelC5

namespace BandCollapse

open MeasureTheory

/-- **`x^b` is integrable on `Ioc 0 c` when `b > -1`.**  Mathlib has the `Ioo` version
(`intervalIntegral.integrableOn_Ioo_rpow_iff`); the endpoint `c` is adjoined by nullity. -/
theorem integrableOn_rpow_Ioc {b c : ℝ} (hb : -1 < b) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ b) (Set.Ioc (0 : ℝ) c) := by
  have hpow : IntegrableOn (fun t : ℝ => t ^ b) (Set.Ioo (0 : ℝ) c) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hc).mpr hb
  have hnull : IntegrableOn (fun t : ℝ => t ^ b) ({c} : Set ℝ) :=
    MeasureTheory.IntegrableOn.of_measure_zero (by simp)
  have h := hpow.union hnull
  rwa [show Set.Ioo (0 : ℝ) c ∪ ({c} : Set ℝ) = Set.Ioc (0 : ℝ) c by
    ext t
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, h2.le⟩
      · subst h
        exact ⟨hc, le_rfl⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr h] at h

/-- **`(1-t)^a` is integrable on `Ioo (1/2) 1` when `a > -1`**, by the reflection `t -> 1-t`
(`integrableOn_image_iff_integrableOn_abs_deriv_smul`). -/
theorem integrableOn_one_sub_rpow {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ a) (Set.Ioo (1 / 2 : ℝ) 1) := by
  have hpow : IntegrableOn (fun s : ℝ => s ^ a) (Set.Ioo (0 : ℝ) (1 / 2)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr ha
  have himg : (fun t : ℝ => 1 - t) '' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Set.Ioo (1 / 2 : ℝ) 1) x := by
    intro x hx
    have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      (hasDerivAt_id (x := x)).const_sub (1 : ℝ)
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => 1 - t) (Set.Ioo (1 / 2 : ℝ) 1) := by
    intro x _ y _ h
    linarith
  have hmain := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Set.Ioo (1 / 2 : ℝ) 1) (f := fun t : ℝ => 1 - t) (f' := fun _ => -1)
    measurableSet_Ioo hderiv hinj (fun s => s ^ a)).mp (by rwa [himg])
  simpa only [abs_neg, abs_one, one_smul] using hmain

end BandCollapse
