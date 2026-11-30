import MellinPow30
import MellinPow20
import MellinPow21
import MellinPow22
import MellinPow23
import MellinPow24
import MellinPow28

namespace BandCollapse

open MeasureTheory

-- The assembly below has to elaborate seven large integrability statements; a generous
-- budget is needed for the definitional-equality checks (the bundled API in `MellinBundle`
-- is cheap, this is the single heavy module).
set_option maxHeartbeats 8000000

/-- The seven large side hypotheses of the final assembly, bundled: the two J-side joint
integrability statements and the five integrability statements for the `C0C`/`J0C` Mellin
integrands and the three contour integrands. -/
structure SectionData (Φ : ℝ → ℂ) (σ : ℝ) (w : ℂ) : Prop where
  hinnerJ : ∀ u : ℝ, 0 < u → Integrable (Function.uncurry (fun v (t : ℝ) =>
      (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))))
    (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))
  hjJ : Integrable (Function.uncurry (fun u (t : ℝ) =>
      (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) u)
        * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))))
    (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))
  hf : Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1) •
      C0C ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) t)
    (volume.restrict (Set.Ioi (0 : ℝ)))
  hg : Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1) •
      J0C ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) t)
    (volume.restrict (Set.Ioi (0 : ℝ)))
  hA : Integrable (cA Φ σ w) (volume : Measure ℝ)
  hB : Integrable (cB Φ σ w) (volume : Measure ℝ)
  hAsym : Integrable (cAsym Φ σ w) (volume : Measure ℝ)

/-- **(7.8), final form**: with the two J-side joint integrability hypotheses and the five
integrability statements supplied as the bundle `data`, everything else — the two
single-contour forms, the symmetry, the three contour integrabilities, the Mellin
integrability of C0C/J0C and all measurabilities — is derived from the model-function
hypotheses. -/
theorem Htilde0_eq_contourRHS_final {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (data : SectionData Φ σ w)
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
  exact Htilde0_eq_contourRHS_full
    (integrable_hintC hφmeas hφb hφsupp hw)
    (aestronglyMeasurable_outerKernel hσ hsupp hcont hMΦ)
    (integrable_hintJ hφmeas hφb hφsupp)
    data.hinnerJ data.hjJ data.hf data.hg data.hA data.hB data.hAsym
    hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hσ2 hw hσw

end BandCollapse
