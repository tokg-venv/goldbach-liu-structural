import MellinJoint

namespace BandCollapse

open MeasureTheory

theorem continuousOn_cpow_kernel_joint {Φ : ℝ → ℂ} {η : ℝ} (hcont : Continuous Φ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1) * Φ p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
  have hlin : Continuous (fun p : ℝ × ℝ => ((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact (continuous_const.add (h1.mul continuous_const)).sub continuous_const
  have hG : ContinuousOn (fun p : ℝ × ℝ =>
      Complex.exp ((Real.log p.2 : ℂ) * (((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1)) * Φ p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
    intro p hp
    have hx0 : p.2 ≠ 0 := ne_of_gt hp
    have hlog : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) p :=
      (Real.continuousAt_log hx0).comp continuous_snd.continuousAt
    have hcast : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.2 : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp hlog
    have hexp : ContinuousAt (fun p : ℝ × ℝ =>
        Complex.exp ((Real.log p.2 : ℂ) * (((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1))) p :=
      Complex.continuous_exp.continuousAt.comp (hcast.mul hlin.continuousAt)
    exact (hexp.mul (hcont.continuousAt.comp continuous_snd.continuousAt)).continuousWithinAt
  refine hG.congr ?_
  intro p hp
  simp only [cpow_ofReal_of_pos hp]

theorem aestronglyMeasurable_cpow_kernel_joint {Φ : ℝ → ℂ} {η : ℝ} (hcont : Continuous Φ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1) * Φ p.2)
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hset : (Set.univ ×ˢ Set.Ioi (0 : ℝ)) = {p : ℝ × ℝ | 0 < p.2} := by
    ext p
    simp
  have hmeas : ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ))))
      = ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [← MeasureTheory.Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (s := Set.univ) (t := Set.Ioi (0 : ℝ))]
    simp
  rw [hmeas, hset]
  refine ContinuousOn.aestronglyMeasurable ?_ ?_
  · exact continuousOn_cpow_kernel_joint (Φ := Φ) (η := η) hcont
  · exact (isOpen_lt continuous_const continuous_snd).measurableSet

end BandCollapse
