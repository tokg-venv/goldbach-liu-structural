import MellinJoint2

namespace BandCollapse

open MeasureTheory

/-- **Joint continuity of `y ↦ y^(g(p)-1) Φ(y)` for an arbitrary continuous exponent `g`.**

Generalizes `continuousOn_cpow_kernel_joint` (which had `g p = η + i p.1`) to any continuous
`g`.  This is what the second exchange needs: the exponent of the second Mellin factor is
`u + i(β - t) - 1`, whose `t`-dependence sits in the imaginary part. -/
theorem continuousOn_cpow_kernel_gen {Φ : ℝ → ℂ} {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hcont : Continuous Φ) :
    ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (g p - 1) * Φ p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
  have hG : ContinuousOn (fun p : ℝ × ℝ =>
      Complex.exp ((Real.log p.2 : ℂ) * (g p - 1)) * Φ p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
    intro p hp
    have hx0 : p.2 ≠ 0 := ne_of_gt hp
    have hlog : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) p :=
      (Real.continuousAt_log hx0).comp continuous_snd.continuousAt
    have hcast : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.2 : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp hlog
    have hgz : ContinuousAt (fun p : ℝ × ℝ => g p - 1) p := hg.continuousAt.sub continuousAt_const
    have hexp : ContinuousAt (fun p : ℝ × ℝ =>
        Complex.exp ((Real.log p.2 : ℂ) * (g p - 1))) p :=
      Complex.continuous_exp.continuousAt.comp (hcast.mul hgz)
    exact (hexp.mul (hcont.continuousAt.comp continuous_snd.continuousAt)).continuousWithinAt
  refine hG.congr ?_
  intro p hp
  show (p.2 : ℂ) ^ (g p - 1) * Φ p.2
      = Complex.exp ((Real.log p.2 : ℂ) * (g p - 1)) * Φ p.2
  rw [cpow_ofReal_of_pos hp]

/-- **Measurability form** for the product measure used by the exchanges. -/
theorem aestronglyMeasurable_cpow_kernel_gen {Φ : ℝ → ℂ} {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hcont : Continuous Φ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (g p - 1) * Φ p.2)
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
  exact (continuousOn_cpow_kernel_gen hg hcont).aestronglyMeasurable
    (isOpen_lt continuous_const continuous_snd).measurableSet

end BandCollapse
