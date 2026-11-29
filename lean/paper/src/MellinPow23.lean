import MellinPow22

namespace BandCollapse

open MeasureTheory

/-- **`C0C` is uniformly bounded**: `‖C0C φ t‖ ≤ M^2 / 3`. -/
theorem C0C_norm_bound {φ : ℝ → ℂ} {M : ℝ} (hφb : ∀ u : ℝ, ‖φ u‖ ≤ M)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (t : ℝ) :
    ‖C0C φ t‖ ≤ M * M * (1 / 3) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hφb 0)
  have hfin : (volume : Measure ℝ) (Set.Ioo (1 / 3 : ℝ) (2 / 3)) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hset : (∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + t))
      = ∫ u in Set.Ioo (1 / 3 : ℝ) (2 / 3), φ u * φ (u + t) := by
    have h1 : (∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + t))
        = ∫ u, (Set.Ioi (0 : ℝ)).indicator (fun u => φ u * φ (u + t)) u := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [h1]
    have h2 : (fun u => (Set.Ioi (0 : ℝ)).indicator (fun u => φ u * φ (u + t)) u)
        = fun u => (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun u => φ u * φ (u + t)) u := by
      funext u
      by_cases hu0 : (0 : ℝ) < u
      · by_cases hu : u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (Set.mem_Ioi.mpr hu0)]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem (Set.mem_Ioi.mpr hu0)]
          have h0 : φ u = 0 := by
            by_contra h
            exact hu (hφsupp u h)
          rw [h0, zero_mul]
      · rw [Set.indicator_of_notMem (by simpa using hu0),
          Set.indicator_of_notMem (by
            simp only [Set.mem_Ioo]
            exact fun h => hu0 (by linarith [h.1]))]
    rw [h2, MeasureTheory.integral_indicator measurableSet_Ioo]
  show ‖∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + t)‖ ≤ M * M * (1 / 3)
  rw [hset]
  have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const (f := fun u : ℝ => φ u * φ (u + t))
    (s := Set.Ioo (1 / 3 : ℝ) (2 / 3)) (μ := (volume : Measure ℝ)) (C := M * M) hfin ?_
  · refine le_trans h ?_
    have hvol : (volume : Measure ℝ).real (Set.Ioo (1 / 3 : ℝ) (2 / 3)) = 1 / 3 := by
      rw [MeasureTheory.Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hvol]
  · intro u hu
    rw [norm_mul]
    exact mul_le_mul (hφb u) (hφb (u + t)) (norm_nonneg _) hM0

/-- **`C0C` vanishes for `t ≥ 1/3`.** -/
theorem C0C_eq_zero_of_ge {φ : ℝ → ℂ}
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {t : ℝ}
    (ht : 1 / 3 ≤ t) : C0C φ t = 0 := by
  show (∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + t)) = 0
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
  intro u hu
  by_cases h1 : φ u = 0
  · rw [h1, zero_mul]
  · have hmem := hφsupp u h1
    have h2 : φ (u + t) = 0 := by
      by_contra h
      have hmem2 := hφsupp (u + t) h
      linarith [hmem.1, hmem2.2, ht]
    rw [h2, mul_zero]

/-- **Mellin integrability of `C0C φ`.** -/
theorem integrable_mellin_C0C {φ : ℝ → ℂ} {M : ℝ} {w : ℂ}
    (hφb : ∀ u : ℝ, ‖φ u‖ ≤ M)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hw : 0 < w.re)
    (hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • C0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1) • C0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hφb 0)
  have hrpow : IntegrableOn (fun t : ℝ => t ^ (w.re - 1)) (Set.Ioo (0 : ℝ) (1 / 3))
      (volume : Measure ℝ) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)]
    linarith
  have hidx : Integrable ((Set.Ioo (0 : ℝ) (1 / 3)).indicator (fun t : ℝ => t ^ (w.re - 1)))
      (volume : Measure ℝ) := MeasureTheory.integrable_indicator_iff measurableSet_Ioo |>.mpr hrpow
  have hg : Integrable (fun t : ℝ => (M * M * (1 / 3))
      * (Set.Ioo (0 : ℝ) (1 / 3)).indicator (fun t : ℝ => t ^ (w.re - 1)) t)
      (((volume : Measure ℝ))) := hidx.const_mul (M * M * (1 / 3))
  have hdom : Integrable (fun t : ℝ => (M * M * (1 / 3))
      * (Set.Ioo (0 : ℝ) (1 / 3)).indicator (fun t : ℝ => t ^ (w.re - 1)) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hg.mono_measure MeasureTheory.Measure.restrict_le_self
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  by_cases hsmall : t < 1 / 3
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) (1 / 3) from ⟨ht0, hsmall⟩)]
    have hnorm : ‖(t : ℂ) ^ (w - 1) • C0C φ t‖ = t ^ (w.re - 1) * ‖C0C φ t‖ := by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      congr 1
    rw [hnorm]
    calc t ^ (w.re - 1) * ‖C0C φ t‖ = ‖C0C φ t‖ * t ^ (w.re - 1) := by ring
      _ ≤ (M * M * (1 / 3)) * t ^ (w.re - 1) :=
          mul_le_mul_of_nonneg_right (C0C_norm_bound hφb hφsupp t)
            (Real.rpow_nonneg ht0.le _)
  · push_neg at hsmall
    have hnot : t ∉ Set.Ioo (0 : ℝ) (1 / 3) := by
      simp only [Set.mem_Ioo]
      exact fun h => not_lt_of_ge hsmall h.2
    rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [C0C_eq_zero_of_ge hφsupp hsmall, smul_zero, norm_zero]

end BandCollapse
