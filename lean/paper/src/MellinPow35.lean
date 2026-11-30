import MellinPow34
import MellinPow31

namespace BandCollapse

open MeasureTheory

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
  have hφ : ∀ u : ℝ, (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro u hu
    have hΦ : Φ u ≠ 0 := by
      intro h0
      exact hu (by rw [h0, mul_zero])
    exact hsupp u hΦ
  have hφb : ∀ u : ℝ, ‖(((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u‖ ≤ 3 * max MΦ 0 :=
    norm_phi_le hMΦ hsupp
  have hφmeas : Measurable (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) :=
    measurable_phi hcont.measurable
  have data : SectionData Φ σ w :=
    { hinnerJ := integrable_hinnerJ hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff
        hcd hdiff' hcd'
      hjJ := integrable_hjJ hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd
        hdiff' hcd'
      hf := integrable_mellin_C0C hφb hφ hw (aestronglyMeasurable_mellin_C0C hφmeas)
      hg := integrable_mellin_J0C hφb hφ (aestronglyMeasurable_mellin_J0C hφmeas)
      hA := integrable_cA hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff'
        hcd' (aestronglyMeasurable_cA hσ hσw hsupp hcont hMΦ)
      hB := integrable_cB hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff'
        hcd' (aestronglyMeasurable_cB hσ hσw hsupp hcont hMΦ)
      hAsym := integrable_cAsym hσ hσw hσ2 hw hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd
        hdiff' hcd' (aestronglyMeasurable_cAsym hσ hσw hsupp hcont hMΦ) }
  exact Htilde0_eq_contourRHS_final data hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd
    hdiff' hcd' hσ2 hw hσw

end BandCollapse
