import MellinPow34
import MellinPow31

namespace BandCollapse

open MeasureTheory

set_option maxHeartbeats 8000000

/-- **(7.8), completely formalised**: for every compactly supported `Φ` with the paper's
smoothness hypotheses, every `σ` with `0 < σ < 1/2` and every `w` with `2σ = Re w`, the
Mellin transform of `H0 = 2C0 - J0` is given by the single contour integral of
`PhiTilde(s) PhiTilde(w-s) K_-(s, w-s)`.  No side integrability hypotheses remain. -/
theorem Htilde0_eq_contourRHS_complete {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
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
    Htilde0 (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) w = contourRHS Φ σ w := by
  set Mφ : ℝ := 3 * max MΦ 0 with hMφ
  have hφb : ∀ u : ℝ, ‖(((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u‖ ≤ Mφ := by
    intro u
    rw [hMφ]
    exact norm_phi_le hMΦ hsupp u
  have hφsupp : ∀ u : ℝ,
      (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro u hu
    have hΦ : Φ u ≠ 0 := by
      intro h0
      exact hu (by rw [h0, mul_zero])
    exact hsupp u hΦ
  have hφmeas : Measurable (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) :=
    measurable_phi hcont.measurable
  refine Htilde0_eq_contourRHS_final ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσ hMΦ hcont hσ hMΦ hcont hM₂ hsupp₂
    hsupp hsupp' hdiff hcd hdiff' hcd' hσ2 hw hσw
  · exact integrable_hinnerJ hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff'
      hcd'
  · exact integrable_hjJ hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
  · exact integrable_mellin_C0C hφb hφsupp hw (aestronglyMeasurable_mellin_C0C hφmeas)
  · exact integrable_mellin_J0C hφb hφsupp (aestronglyMeasurable_mellin_J0C hφmeas)
  · exact integrable_cA hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
      (aestronglyMeasurable_cA hσ hσw hsupp hcont hMΦ)
  · exact integrable_cB hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
      (aestronglyMeasurable_cB hσ hσw hsupp hcont hMΦ)
  · exact integrable_cAsym hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd
      hdiff' hcd' (aestronglyMeasurable_cAsym hσ hσw hsupp hcont hMΦ)

end BandCollapse
