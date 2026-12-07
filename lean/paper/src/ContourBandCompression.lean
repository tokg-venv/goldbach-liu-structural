import ContourClosedBand
import ContourHilbertOperator

/-! # Orthogonal compression of the residual operator to the closed Fourier band -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace BandCollapse

private abbrev BoundaryLp := Lp ℂ 2 (volume : Measure ℝ)

private def fourierSupportSpace (Ξ : ℝ) : Submodule ℂ BoundaryLp where
  carrier := {f | ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 f : BoundaryLp) x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂volume, _ → (𝓕 (0 : BoundaryLp) : BoundaryLp) x = 0
    rw [FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx using fun _ => hx
  add_mem' := by
    intro f g hf hg
    change ∀ᵐ x ∂volume, _ → (𝓕 (f+g) : BoundaryLp) x = 0
    rw [FourierTransform.fourier_add]
    filter_upwards [hf,hg,Lp.coeFn_add (𝓕 f : BoundaryLp) (𝓕 g : BoundaryLp)] with x hx hy he hb
    exact he.trans (by change (𝓕 f : BoundaryLp) x + (𝓕 g : BoundaryLp) x = 0; rw [hx hb,hy hb,add_zero])
  smul_mem' := by
    intro c f hf
    change ∀ᵐ x ∂volume, _ → (𝓕 (c • f) : BoundaryLp) x = 0
    rw [FourierTransform.fourier_smul]
    filter_upwards [hf,Lp.coeFn_smul c (𝓕 f : BoundaryLp)] with x hx he hb
    simp [he,hx hb]

private theorem isClosed_fourierSupportSpace (Ξ : ℝ) :
    IsClosed ((fourierSupportSpace Ξ : Submodule ℂ BoundaryLp) : Set BoundaryLp) := by
  let S := {x : ℝ | bandRadius Ξ < |x|}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hμ : (volume : Measure ℝ).restrict S ≤ (1 : ENNReal) • volume := by simpa only [one_smul] using (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := S))
  let R : BoundaryLp →L[ℝ] Lp ℂ 2 (volume.restrict S) := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  have he (f : BoundaryLp) : f ∈ fourierSupportSpace Ξ ↔ R (𝓕 f) = 0 := by
    change (∀ᵐ x ∂volume, x ∈ S → (𝓕 f : BoundaryLp) x = 0) ↔ _
    rw [← ae_restrict_iff' hS]
    have hr := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ (𝓕 f : BoundaryLp)
    have hz := Lp.coeFn_zero ℂ 2 (volume.restrict S)
    constructor
    · intro hs
      change ⇑(𝓕 f : BoundaryLp) =ᵐ[volume.restrict S] (0 : ℝ → ℂ) at hs
      exact Lp.ext (hr.trans (hs.trans hz.symm))
    · intro h
      change ⇑(R (𝓕 f)) =ᵐ[volume.restrict S] ⇑(𝓕 f : BoundaryLp) at hr
      rw [h] at hr
      exact hr.symm.trans hz
  have e : ((fourierSupportSpace Ξ : Submodule ℂ BoundaryLp) : Set BoundaryLp) =
      {f : BoundaryLp | R (𝓕 f) = 0} := Set.ext he
  rw [e]
  exact isClosed_eq (R.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous) continuous_const

/-- Two independent boundary classes with Fourier support in the prescribed closed band. -/
def contourFourierBand (Ξ : ℝ) : Submodule ℂ ContourHilbert :=
  (fourierSupportSpace Ξ).comap (WithLp.fstL 2 ℂ BoundaryLp BoundaryLp).toLinearMap ⊓
  (fourierSupportSpace Ξ).comap (WithLp.sndL 2 ℂ BoundaryLp BoundaryLp).toLinearMap

theorem mem_contourFourierBand {Ξ : ℝ} {v : ContourHilbert} :
    v ∈ contourFourierBand Ξ ↔
      (∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.ofLp.1 : BoundaryLp) x = 0) ∧
      (∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.ofLp.2 : BoundaryLp) x = 0) := Iff.rfl

instance (Ξ : ℝ) : CompleteSpace (contourFourierBand Ξ) :=
  ((isClosed_fourierSupportSpace Ξ).preimage (WithLp.fstL 2 ℂ BoundaryLp BoundaryLp).continuous |>.inter
    ((isClosed_fourierSupportSpace Ξ).preimage (WithLp.sndL 2 ℂ BoundaryLp BoundaryLp).continuous)).completeSpace_coe

/-- The entire low-frequency block of the original continued contour operator
vanishes. Equivalently its matrix elements vanish between any two vectors
in the band, including at the threshold and on coincident lines. -/
theorem residual_fourierBand_compression_eq_zero {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ ≤ (N:ℝ)/2) :
    (contourFourierBand Ξ).orthogonalProjectionOnto.comp
      ((residualContourOperator N hα hβ hα' hβ').comp (contourFourierBand Ξ).subtypeL) = 0 := by
  let H := contourFourierBand Ξ
  let T := residualContourOperator N hα hβ hα' hβ'
  let C := H.orthogonalProjectionOnto.comp (T.comp H.subtypeL)
  change C = 0
  apply ContinuousLinearMap.coe_injective
  apply (inner_map_self_eq_zero C.toLinearMap).mp
  intro x
  obtain ⟨ha,hb⟩ := mem_contourFourierBand.mp x.property
  change inner ℂ (H.orthogonalProjectionOnto (T (x : ContourHilbert))) x = 0
  rw [H.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have he := residualContourOperator_matrix (N := N) hα hβ hα' hβ' x x
    (⇑x.val.ofLp.1,⇑x.val.ofLp.2) (⇑x.val.ofLp.1,⇑x.val.ofLp.2)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  exact he.trans (T_Nc_vanishes_on_closed_fourier_band hα hβ hα' hβ' hΞ hband x.val.ofLp
    (⇑x.val.ofLp.1,⇑x.val.ofLp.2) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl ha hb)

end BandCollapse
