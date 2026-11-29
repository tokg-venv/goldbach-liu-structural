import MellinPow19

namespace BandCollapse

open MeasureTheory

/-- **(7.8), instantiated**: the two single-contour identities `hC`, `hJ` of round 78 are now
supplied by the theorems `mellin_C0C_contour'` (round 70) and `mellin_J0C_contour` (round 76),
so this version depends only on the model-function hypotheses plus the explicit integrability
of the various explicit kernels. -/
theorem Htilde0_eq_contourRHS_full {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hintC : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.1 : ℂ) ^ (w - 1)) * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) (p.2 - p.1))
          * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) p.2) else 0)
      (volume.prod volume))
    (hFmeas : AEStronglyMeasurable (outerKernel Φ σ w)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hintJ : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.2 : ℂ) ^ (w - 1)) * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) p.1)
          * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) (p.2 - p.1)) else 0)
      (volume.prod volume))
    (hinnerJ : ∀ u : ℝ, 0 < u → Integrable (Function.uncurry (fun v (t : ℝ) =>
        (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume)))
    (hjJ : Integrable (Function.uncurry (fun u (t : ℝ) =>
        (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) u)
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hf : Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1) • C0C ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) t)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1) • J0C ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) t)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hA : Integrable (cA Φ σ w) (volume : Measure ℝ))
    (hB : Integrable (cB Φ σ w) (volume : Measure ℝ))
    (hAsym : Integrable (cAsym Φ σ w) (volume : Measure ℝ))
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) (hσw : 2 * σ = w.re) :
    Htilde0 ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) w = contourRHS Φ σ w := by
  refine Htilde0_eq_contourRHS hf hg ?_ ?_ hA hB hAsym hσw
  · simpa only [cA] using mellin_C0C_contour' (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) (w := w)
      hintC hFmeas hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hσ2 hw
  · simpa only [cB] using mellin_J0C_contour (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) (w := w)
      hintJ hinnerJ hjJ hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'

end BandCollapse
