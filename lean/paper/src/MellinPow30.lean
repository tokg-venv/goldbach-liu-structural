import MellinPow29

namespace BandCollapse

open MeasureTheory

/-- Kernel measurability of the J0C double-integral hint. -/
theorem measurable_hintJ_kernel {φ : ℝ → ℂ} {w : ℂ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then (p.2 : ℂ) ^ (w - 1) * φ p.1 * φ (p.2 - p.1) else 0) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
    have hA : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurable_fst measurableSet_Ioi
    have hB : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := by
      have hEq : {p : ℝ × ℝ | p.1 < p.2} = {p : ℝ × ℝ | 0 < p.2 - p.1} := by
        ext p
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hEq]
      exact (measurable_snd.sub measurable_fst) measurableSet_Ioi
    exact hA.inter hB
  have hval : Measurable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (w - 1) * φ p.1 * φ (p.2 - p.1)) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (w - 1)) :=
      measurable_cpow_comp (Complex.measurable_ofReal.comp measurable_snd) measurable_const
    have h2 : Measurable (fun p : ℝ × ℝ => φ p.1) := hφ.comp measurable_fst
    have h3 : Measurable (fun p : ℝ × ℝ => φ (p.2 - p.1)) :=
      hφ.comp (measurable_snd.sub measurable_fst)
    exact h1.mul h2 |>.mul h3
  exact Measurable.ite hset hval measurable_const

/-- **Integrability of the J0C double-integral kernel** (`hintJ` of `mellin_J0C_contour`). -/
theorem integrable_hintJ {φ : ℝ → ℂ} {M : ℝ} {w : ℂ} (hφ : Measurable φ)
    (hφb : ∀ u : ℝ, ‖φ u‖ ≤ M)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then (p.2 : ℂ) ^ (w - 1) * φ p.1 * φ (p.2 - p.1) else 0)
      (volume.prod volume) := by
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
    · push Not at hα
      exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1.le hα.le)
        (le_max_left _ _)
  have hA : Integrable ((Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)))
      (volume : Measure ℝ) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact MeasureTheory.integrableOn_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (by simp)
  have hB : Integrable ((Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ : ℝ => (1 : ℝ)))
      (volume : Measure ℝ) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact MeasureTheory.integrableOn_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (by simp)
  have hdom0 : Integrable (fun p : ℝ × ℝ =>
      (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.1
        * (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.2)
      (volume.prod volume) := hA.mul_prod hB
  have hdom : Integrable (fun p : ℝ × ℝ => M * M * K *
      ((Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.1
        * (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.2))
      (volume.prod volume) := hdom0.const_mul (M * M * K)
  refine hdom.mono' (measurable_hintJ_kernel (φ := φ) (w := w) hφ).aestronglyMeasurable ?_
  have hAnn : ∀ x : ℝ, (0 : ℝ) ≤ (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator
      (fun _ : ℝ => (1 : ℝ)) x := by
    intro x
    by_cases hmem : x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
    · rw [Set.indicator_of_mem hmem]
      norm_num
    · rw [Set.indicator_of_notMem hmem]
  have hBnn : ∀ y : ℝ, (0 : ℝ) ≤ (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator
      (fun _ : ℝ => (1 : ℝ)) y := by
    intro y
    by_cases hmem : y ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3)
    · rw [Set.indicator_of_mem hmem]
      norm_num
    · rw [Set.indicator_of_notMem hmem]
  have hRHSnn : ∀ p : ℝ × ℝ, (0 : ℝ) ≤ M * M * K *
      ((Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.1
        * (Set.Ioo (2 / 3 : ℝ) (4 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.2) :=
    fun p => mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hKnn)
      (mul_nonneg (hAnn p.1) (hBnn p.2))
  filter_upwards with p
  by_cases hcond : 0 < p.1 ∧ p.1 < p.2
  · rw [ite_eq_left hcond]
    by_cases h1 : φ p.1 = 0
    · rw [h1, mul_zero, zero_mul, norm_zero]
      exact hRHSnn p
    · by_cases h2 : φ (p.2 - p.1) = 0
      · rw [h2, mul_zero, norm_zero]
        exact hRHSnn p
      · have hm1 := hφsupp p.1 h1
        have hm2 := hφsupp (p.2 - p.1) h2
        have hp2 : p.2 ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3) := by
          constructor
          · linarith [hm1.1, hm2.1]
          · linarith [hm1.2, hm2.2]
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hp2]
        have hnorm : ‖(p.2 : ℂ) ^ (w - 1) * φ p.1 * φ (p.2 - p.1)‖
            = ‖(p.2 : ℂ) ^ (w - 1)‖ * ‖φ p.1‖ * ‖φ (p.2 - p.1)‖ := by
          rw [norm_mul, norm_mul]
        rw [hnorm, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hm1.1, hm2.1] :
          (0 : ℝ) < p.2)]
        have h1' : ‖φ p.1‖ ≤ M := hφb p.1
        have h2' : ‖φ (p.2 - p.1)‖ ≤ M := hφb (p.2 - p.1)
        have hK' : p.2 ^ (w.re - 1) ≤ K := hrpow_le p.2 hp2
        calc p.2 ^ (w.re - 1) * ‖φ p.1‖ * ‖φ (p.2 - p.1)‖
            ≤ K * M * M := by
              refine mul_le_mul (mul_le_mul hK' h1' (norm_nonneg _) hKnn) h2' (norm_nonneg _) ?_
              exact mul_nonneg hKnn hM0
          _ = M * M * K * (1 * 1) := by ring
  · rw [ite_eq_right hcond, norm_zero]
    exact hRHSnn p

end BandCollapse
