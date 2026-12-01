import MellinPow28

namespace BandCollapse

open MeasureTheory

/-- Kernel measurability of the C0C double-integral hint. -/
theorem measurable_hintC_kernel {φ : ℝ → ℂ} {w : ℂ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then (p.1 : ℂ) ^ (w - 1) * φ (p.2 - p.1) * φ p.2 else 0) := by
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
      (p.1 : ℂ) ^ (w - 1) * φ (p.2 - p.1) * φ p.2) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (w - 1)) :=
      measurable_cpow_comp (Complex.measurable_ofReal.comp measurable_fst) measurable_const
    have h2 : Measurable (fun p : ℝ × ℝ => φ (p.2 - p.1)) :=
      hφ.comp (measurable_snd.sub measurable_fst)
    have h3 : Measurable (fun p : ℝ × ℝ => φ p.2) := hφ.comp measurable_snd
    exact h1.mul h2 |>.mul h3
  exact Measurable.ite hset hval measurable_const

/-- **Integrability of the C0C double-integral kernel** (`hintC` of `mellin_C0C_contour'`). -/
theorem integrable_hintC {φ : ℝ → ℂ} {M : ℝ} {w : ℂ} (hφ : Measurable φ)
    (hφb : ∀ u : ℝ, ‖φ u‖ ≤ M)
    (hφsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hw : 0 < w.re) :
    Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then (p.1 : ℂ) ^ (w - 1) * φ (p.2 - p.1) * φ p.2 else 0)
      (volume.prod volume) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hφb 0)
  have hrpow : IntegrableOn (fun x : ℝ => x ^ (w.re - 1)) (Set.Ioo (0 : ℝ) (1 / 3))
      (volume : Measure ℝ) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)]
    linarith
  have hA : Integrable ((Set.Ioo (0 : ℝ) (1 / 3)).indicator
      (fun x : ℝ => x ^ (w.re - 1))) (volume : Measure ℝ) :=
    MeasureTheory.integrable_indicator_iff measurableSet_Ioo |>.mpr hrpow
  have hB : Integrable ((Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator
      (fun _ : ℝ => (1 : ℝ))) (volume : Measure ℝ) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact MeasureTheory.integrableOn_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (by simp)
  have hdom0 : Integrable (fun p : ℝ × ℝ =>
      (Set.Ioo (0 : ℝ) (1 / 3)).indicator (fun x : ℝ => x ^ (w.re - 1)) p.1
        * (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.2)
      (volume.prod volume) := hA.mul_prod hB
  have hdom : Integrable (fun p : ℝ × ℝ => M * M *
      ((Set.Ioo (0 : ℝ) (1 / 3)).indicator (fun x : ℝ => x ^ (w.re - 1)) p.1
        * (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.2))
      (volume.prod volume) := hdom0.const_mul (M * M)
  refine hdom.mono' (measurable_hintC_kernel (φ := φ) (w := w) hφ).aestronglyMeasurable ?_
  have hAnn : ∀ x : ℝ, (0 : ℝ) ≤ (Set.Ioo (0 : ℝ) (1 / 3)).indicator
      (fun y : ℝ => y ^ (w.re - 1)) x := by
    intro x
    by_cases hmem : x ∈ Set.Ioo (0 : ℝ) (1 / 3)
    · rw [Set.indicator_of_mem hmem]
      exact Real.rpow_nonneg (le_of_lt hmem.1) _
    · rw [Set.indicator_of_notMem hmem]
  have hBnn : ∀ y : ℝ, (0 : ℝ) ≤ (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator
      (fun _ : ℝ => (1 : ℝ)) y := by
    intro y
    by_cases hmem : y ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
    · rw [Set.indicator_of_mem hmem]
      norm_num
    · rw [Set.indicator_of_notMem hmem]
  have hRHSnn : ∀ p : ℝ × ℝ, (0 : ℝ) ≤ M * M *
      ((Set.Ioo (0 : ℝ) (1 / 3)).indicator (fun x : ℝ => x ^ (w.re - 1)) p.1
        * (Set.Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ : ℝ => (1 : ℝ)) p.2) :=
    fun p => mul_nonneg (mul_nonneg hM0 hM0) (mul_nonneg (hAnn p.1) (hBnn p.2))
  filter_upwards with p
  by_cases hcond : 0 < p.1 ∧ p.1 < p.2
  · rw [ite_eq_left hcond]
    by_cases h1 : φ (p.2 - p.1) = 0
    · rw [h1, mul_zero, zero_mul, norm_zero]
      exact hRHSnn p
    · by_cases h2 : φ p.2 = 0
      · rw [h2, mul_zero, norm_zero]
        exact hRHSnn p
      · have hm1 := hφsupp (p.2 - p.1) h1
        have hm2 := hφsupp p.2 h2
        have hp1 : 0 < p.1 := hcond.1
        have hp1' : p.1 < 1 / 3 := by linarith [hm1.1, hm2.2]
        rw [Set.indicator_of_mem (show p.1 ∈ Set.Ioo (0 : ℝ) (1 / 3) from ⟨hp1, hp1'⟩),
          Set.indicator_of_mem hm2]
        have hnorm : ‖(p.1 : ℂ) ^ (w - 1) * φ (p.2 - p.1) * φ p.2‖
            = ‖(p.1 : ℂ) ^ (w - 1)‖ * ‖φ (p.2 - p.1)‖ * ‖φ p.2‖ := by
          rw [norm_mul, norm_mul]
        rw [hnorm, Complex.norm_cpow_eq_rpow_re_of_pos hp1]
        have h1' : ‖φ (p.2 - p.1)‖ ≤ M := hφb (p.2 - p.1)
        have h2' : ‖φ p.2‖ ≤ M := hφb p.2
        have hrpownn : (0 : ℝ) ≤ p.1 ^ (w.re - 1) := Real.rpow_nonneg hp1.le _
        calc p.1 ^ (w.re - 1) * ‖φ (p.2 - p.1)‖ * ‖φ p.2‖
            ≤ p.1 ^ (w.re - 1) * M * M := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h1' hrpownn) h2' (norm_nonneg _) ?_
              exact mul_nonneg hrpownn hM0
          _ = M * M * (p.1 ^ (w.re - 1) * 1) := by ring
  · rw [ite_eq_right hcond, norm_zero]
    exact hRHSnn p

end BandCollapse
