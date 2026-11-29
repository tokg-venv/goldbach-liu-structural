import MellinPow27

namespace BandCollapse

open MeasureTheory

/-- Measurability of `a ↦ f a ^ g a` for measurable complex-valued `f`, `g`. -/
theorem measurable_cpow_comp {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => f a ^ g a) := by
  have hfun : (fun a => f a ^ g a)
      = fun a => if f a = 0 then (if g a = 0 then (1 : ℂ) else 0)
          else Complex.exp (Complex.log (f a) * g a) := by
    funext a
    rw [Complex.cpow_def]
  rw [hfun]
  refine Measurable.ite (hf (measurableSet_singleton 0)) ?_ ?_
  · exact Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const
  · exact Complex.measurable_exp.comp ((Complex.measurable_log.comp hf).mul hg)

/-- Measurability of the Mellin integrand of `C0C` (the `hmeas` of `integrable_mellin_C0C`). -/
theorem aestronglyMeasurable_mellin_C0C {φ : ℝ → ℂ} {w : ℂ} (hφ : Measurable φ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • C0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm : Measurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • C0C φ t) :=
    (measurable_cpow_comp Complex.measurable_ofReal measurable_const).smul
      (measurable_C0C hφ)
  exact hm.aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self

/-- Measurability of the Mellin integrand of `J0C`. -/
theorem aestronglyMeasurable_mellin_J0C {φ : ℝ → ℂ} {w : ℂ} (hφ : Measurable φ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • J0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm : Measurable (fun t : ℝ => (t : ℂ) ^ (w - 1) • J0C φ t) :=
    (measurable_cpow_comp Complex.measurable_ofReal measurable_const).smul
      (measurable_J0C hφ)
  exact hm.aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self

/-- **Measurability of the outer kernel `outerKernel`** (the `hFmeas` hypothesis). -/
theorem aestronglyMeasurable_outerKernel {Φ : ℝ → ℂ} {σ M : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) :
    AEStronglyMeasurable (outerKernel Φ σ w)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  have hφ : Measurable (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) :=
    measurable_phi hcont.measurable
  have hc : 0 < σ / 2 := by positivity
  have hmellin : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_mellin_vertical (c := σ / 2) hc hsupp hcont hM (by linarith)
  have hz : Measurable (fun p : ℝ × ℝ => (σ : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have hcc : Continuous (fun p : ℝ × ℝ => (σ : ℂ) + (p.2 : ℂ) * Complex.I) := by
      continuity
    exact hcc.measurable
  have h1 : Measurable (fun p : ℝ × ℝ => (((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1) :=
    hφ.comp measurable_fst
  have h2 : Measurable (fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    hmellin.measurable.comp measurable_snd
  have h3 : Measurable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I))) :=
    measurable_cpow_comp (Complex.measurable_ofReal.comp measurable_fst)
      (measurable_const.sub measurable_const |>.sub hz)
  have hu : Measurable (fun p : ℝ × ℝ =>
      (1 / 2 : ℂ) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    have hcc : Continuous (fun p : ℝ × ℝ =>
        (1 / 2 : ℂ) - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      continuity
    exact hcc.measurable
  have h4 : Measurable (fun p : ℝ × ℝ =>
      Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) w) :=
    measurable_beta_both hu measurable_const
  have hfun : outerKernel Φ σ w = fun p : ℝ × ℝ =>
      (((Real.sqrt p.1 : ℝ)) : ℂ)⁻¹ * Φ p.1
        * (mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)
          * (((p.1 : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)))
            * Beta (1 / 2 - ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) w)) := rfl
  rw [hfun]
  exact (h1.mul (h2.mul (h3.mul h4))).aestronglyMeasurable

end BandCollapse
