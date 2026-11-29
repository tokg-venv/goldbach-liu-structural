import MellinPow23

namespace BandCollapse

open MeasureTheory

/-- **`J0C` is uniformly bounded**: `‖J0C φ t‖ ≤ M^2/3`. -/
theorem J0C_norm_bound {φ : ℝ → ℂ} {M : ℝ} (hφb : ∀ u : ℝ, ‖φ u‖ ≤ M)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (t : ℝ) :
    ‖J0C φ t‖ ≤ M * M * (1 / 3) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hφb 0)
  have hset : (∫ u in Set.Ioc (0 : ℝ) t, φ u * φ (t - u))
      = ∫ u in (Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3)), φ u * φ (t - u) := by
    have h1 : (∫ u in Set.Ioc (0 : ℝ) t, φ u * φ (t - u))
        = ∫ u, (Set.Ioc (0 : ℝ) t).indicator (fun u => φ u * φ (t - u)) u := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [h1]
    have h2 : (fun u => (Set.Ioc (0 : ℝ) t).indicator (fun u => φ u * φ (t - u)) u)
        = fun u => (Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator
            (fun u => φ u * φ (t - u)) u := by
      funext u
      by_cases hu : u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
      · by_cases hu2 : u ∈ Set.Ioc (0 : ℝ) t
        · rw [Set.indicator_of_mem hu2, Set.indicator_of_mem (Set.mem_inter hu2 hu)]
        · rw [Set.indicator_of_notMem hu2,
            Set.indicator_of_notMem (fun h => hu2 h.1)]
      · have hf0 : φ u = 0 := by
          by_contra h
          exact hu (hφsupp u h)
        by_cases hu2 : u ∈ Set.Ioc (0 : ℝ) t
        · rw [Set.indicator_of_mem hu2, hf0, zero_mul,
            Set.indicator_of_notMem (fun h => hu h.2)]
        · rw [Set.indicator_of_notMem hu2,
            Set.indicator_of_notMem (fun h => hu h.2)]
    rw [h2, MeasureTheory.integral_indicator (measurableSet_Ioc.inter measurableSet_Ioo)]
  show ‖∫ u in Set.Ioc (0 : ℝ) t, φ u * φ (t - u)‖ ≤ M * M * (1 / 3)
  rw [hset]
  have hfinite : (volume : Measure ℝ)
      (Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3)) < ⊤ := by
    have h1 : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3))
        ≤ volume (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
      MeasureTheory.measure_mono Set.inter_subset_right
    have h2 : (volume : Measure ℝ) (Set.Ioo (1 / 3 : ℝ) (2 / 3)) < ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt h1 h2
  have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (f := fun u : ℝ => φ u * φ (t - u))
    (s := Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (μ := (volume : Measure ℝ))
    (C := M * M) hfinite ?_
  · refine le_trans h ?_
    have hreal : (volume : Measure ℝ).real
        (Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3)) ≤ 1 / 3 := by
      have hIooFin : (volume : Measure ℝ) (Set.Ioo (1 / 3 : ℝ) (2 / 3)) ≠ ⊤ := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top
      have hmono : (volume : Measure ℝ)
          (Set.Ioc (0 : ℝ) t ∩ Set.Ioo (1 / 3 : ℝ) (2 / 3))
          ≤ volume (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
        MeasureTheory.measure_mono Set.inter_subset_right
      rw [MeasureTheory.Measure.real]
      have h2 := ENNReal.toReal_mono hIooFin hmono
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)] at h2
      linarith [h2]
    exact mul_le_mul_of_nonneg_left hreal (mul_nonneg hM0 hM0)
  · intro u hu
    rw [norm_mul]
    exact mul_le_mul (hφb u) (hφb (t - u)) (norm_nonneg _) hM0

/-- **`J0C` vanishes off `(2/3, 4/3)`.** -/
theorem J0C_eq_zero_of_notMem {φ : ℝ → ℂ}
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {t : ℝ}
    (ht : t ∉ Set.Ioo (2 / 3 : ℝ) (4 / 3)) : J0C φ t = 0 := by
  show (∫ u in Set.Ioc (0 : ℝ) t, φ u * φ (t - u)) = 0
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
  intro u hu
  by_cases h1 : φ u = 0
  · rw [h1, zero_mul]
  · have hmem := hφsupp u h1
    by_cases h2 : φ (t - u) = 0
    · rw [h2, mul_zero]
    · have hmem2 := hφsupp (t - u) h2
      exfalso
      simp only [Set.mem_Ioo] at ht hmem hmem2
      by_cases hle : t ≤ 2 / 3
      · linarith [hmem.1, hmem2.1, hle]
      · push_neg at hle
        have hge : 4 / 3 ≤ t := by
          by_contra hlt
          push_neg at hlt
          exact ht ⟨hle, hlt⟩
        linarith [hmem.2, hmem2.2, hge]

/-- **Mellin integrability of `J0C φ`.** -/
theorem integrable_mellin_J0C {φ : ℝ → ℂ} {M : ℝ} {w : ℂ}
    (hφb : ∀ u : ℝ, ‖φ u‖ ≤ M)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • J0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1) • J0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hφb 0)
  set K : ℝ := max ((2 / 3 : ℝ) ^ (w.re - 1)) ((4 / 3 : ℝ) ^ (w.re - 1)) with hK
  have hKnn : (0 : ℝ) ≤ K := by
    rw [hK]
    exact le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
  have hrpow_le : ∀ r ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3), r ^ (w.re - 1) ≤ K := by
    intro r hr
    rw [hK]
    by_cases hα : 0 ≤ w.re - 1
    · exact le_trans (Real.rpow_le_rpow (by linarith [hr.1]) hr.2.le hα) (le_max_right _ _)
    · push_neg at hα
      exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1.le hα.le)
        (le_max_left _ _)
  have hfinIoo : (volume : Measure ℝ) (Set.Ioo (2 / 3 : ℝ) (4 / 3)) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hone : Integrable ((Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ => (1 : ℝ)))
      (volume : Measure ℝ) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (by simp)
  have hdom0 : Integrable (fun t : ℝ => (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator
      (fun _ : ℝ => (K * (M * M * (1 / 3)))) t) (volume : Measure ℝ) := by
    have h := hone.const_mul (K * (M * M * (1 / 3)))
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    change K * (M * M * (1 / 3)) * (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ => (1 : ℝ)) t
      = (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ => (K * (M * M * (1 / 3)))) t
    by_cases ht : t ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  have hdom : Integrable (fun t : ℝ => (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator
      (fun _ : ℝ => (K * (M * M * (1 / 3)))) t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hdom0.mono_measure MeasureTheory.Measure.restrict_le_self
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  by_cases hmem : t ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3)
  · rw [Set.indicator_of_mem hmem]
    have hnorm : ‖(t : ℂ) ^ (w - 1) • J0C φ t‖ = t ^ (w.re - 1) * ‖J0C φ t‖ := by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      congr 1
    rw [hnorm]
    have h1 : t ^ (w.re - 1) ≤ K := hrpow_le t hmem
    exact mul_le_mul h1 (J0C_norm_bound hφb hφsupp t) (norm_nonneg _) hKnn
  · rw [Set.indicator_of_notMem hmem]
    rw [J0C_eq_zero_of_notMem hφsupp hmem, smul_zero, norm_zero]

end BandCollapse
