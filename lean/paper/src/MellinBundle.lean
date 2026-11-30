import MellinPow35

namespace BandCollapse

open MeasureTheory

/-- The model-function hypotheses on `Φ` used in §7 of Li–Liu: boundedness, continuity,
compact support in `[1/3, 2/3]`, and bounded first and second derivatives.

This bundles the ten hypotheses that the theorems of `MellinPow20`–`MellinPow35` take
separately, so that user-facing statements stay short and elaborate quickly. -/
structure PhiModel (Φ : ℝ → ℂ) (M₂ MΦ : ℝ) : Prop where
  hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ
  hcont : Continuous Φ
  hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂
  hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
  hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
  hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
  hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x
  hcd : Continuous (deriv Φ)
  hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x
  hcd' : Continuous (deriv (deriv Φ))

/-- The model hypotheses together with the contour parameters of (7.8): `σ` with
`0 < σ < 1/2`, and `w` with `Re w > 0` and `2σ = Re w`. -/
structure ModelHyp (Φ : ℝ → ℂ) (M₂ MΦ σ : ℝ) (w : ℂ) extends PhiModel Φ M₂ MΦ where
  hσ2 : σ < 1 / 2
  hw : 0 < w.re
  hσw : 2 * σ = w.re

/-- `0 < σ` follows from the model hypotheses. -/
theorem ModelHyp.pos {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ} (h : ModelHyp Φ M₂ MΦ σ w) :
    0 < σ := by
  linarith [h.hσw, h.hw]

/-- **(7.8)** in bundled form: the Mellin transform of `H0 = 2C0 - J0` equals the single
contour integral of `PhiTilde(s) PhiTilde(w-s) K_-(s, w-s)`. -/
theorem Htilde0_eq_contourRHS_model {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (h : ModelHyp Φ M₂ MΦ σ w) :
    Htilde0 (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) w = contourRHS Φ σ w :=
  Htilde0_eq_contourRHS_complete h.pos h.hMΦ h.hcont h.hM₂ h.hsupp₂ h.hsupp h.hsupp'
    h.hdiff h.hcd h.hdiff' h.hcd' h.hσ2 h.hw h.hσw

/-- Bundled form of the first contour integrability. -/
theorem integrable_cA_model {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (h : ModelHyp Φ M₂ MΦ σ w) :
    Integrable (cA Φ σ w) (volume : Measure ℝ) :=
  integrable_cA h.pos h.hσw h.hσ2 h.hw h.hMΦ h.hcont h.hM₂ h.hsupp₂ h.hsupp h.hsupp'
    h.hdiff h.hcd h.hdiff' h.hcd'
    (aestronglyMeasurable_cA h.pos h.hσw h.hsupp h.hcont h.hMΦ)

/-- Bundled form of the second contour integrability. -/
theorem integrable_cB_model {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (h : ModelHyp Φ M₂ MΦ σ w) :
    Integrable (cB Φ σ w) (volume : Measure ℝ) :=
  integrable_cB h.pos h.hσw h.hσ2 h.hw h.hMΦ h.hcont h.hM₂ h.hsupp₂ h.hsupp h.hsupp'
    h.hdiff h.hcd h.hdiff' h.hcd'
    (aestronglyMeasurable_cB h.pos h.hσw h.hsupp h.hcont h.hMΦ)

/-- Bundled form of the third contour integrability. -/
theorem integrable_cAsym_model {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (h : ModelHyp Φ M₂ MΦ σ w) :
    Integrable (cAsym Φ σ w) (volume : Measure ℝ) :=
  integrable_cAsym h.pos h.hσw h.hσ2 h.hw h.hMΦ h.hcont h.hM₂ h.hsupp₂ h.hsupp h.hsupp'
    h.hdiff h.hcd h.hdiff' h.hcd'
    (aestronglyMeasurable_cAsym h.pos h.hσw h.hsupp h.hcont h.hMΦ)

end BandCollapse
