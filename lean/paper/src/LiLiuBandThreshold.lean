import ContourBandThreshold
import SectionSevenOriginalNorm

/-! # The exact band edge on Li–Liu's original Hardy-space operator -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ConditionalGoldbach
namespace BandCollapse

/-- The band subspace in Li–Liu's original Hardy Hilbert space, defined by
the Fourier support of its actual left and right traces. -/
def originalHardyFourierBand {a b : ℝ} (hab : a<b) (Ξ : ℝ) : Submodule ℂ (ConditionalGoldbach.HardySpace a b) :=
  (contourFourierBand Ξ).comap (hardyTraceIsometry hab).toLinearMap

instance {a b : ℝ} (hab : a<b) (Ξ : ℝ) : CompleteSpace (originalHardyFourierBand hab Ξ) := by
  have hc : IsClosed ((contourFourierBand Ξ : Submodule ℂ ContourHilbert) : Set ContourHilbert) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace (contourFourierBand Ξ))).isClosed
  exact (hc.preimage (hardyTraceIsometry hab).continuous).completeSpace_coe

/-- A smooth common contour density has these same two boundary traces in
the Fourier–Laplace realization used to define the original residual operator. -/
theorem appendixBand_original_representation {a b Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (hab : a<b) (B : AppendixBand a b Ξ Ψ h) :
    ∃ ψ : ConditionalGoldbach.HardySpace a b, ψ ∈ originalHardyFourierBand hab Ξ ∧
      ⇑(hardyTraceIsometry hab ψ).ofLp.1 =ᵐ[volume] h.1 ∧ ⇑(hardyTraceIsometry hab ψ).ofLp.2 =ᵐ[volume] h.2 ∧
      ∀ s ∈ ConditionalGoldbach.strip a b, fourierLaplace ψ s = holBand Ψ s := by
  obtain ⟨C,hC,bound⟩ := holBand_strip_decay (a := a) (b := b) 1 B.compact B.smooth
  have hol : Differentiable ℂ (holBand Ψ) := holBand_differentiableAt B.compact B.smooth
  have major (x : ℝ) (hx : x ∈ Set.Icc a b) (t : ℝ) :
      ‖holBand Ψ (line x t)‖^2 ≤ C^2 * (1+t^2)⁻¹ := by
    have ht : 0 < 1+t^2 := by positivity
    rw [← div_eq_mul_inv,le_div_iff₀ ht]
    have raw : (1+|t|)*‖holBand Ψ (line x t)‖ ≤ C := by simpa only [pow_one,ConditionalGoldbach.line] using bound x hx t
    have sq := mul_self_le_mul_self (by positivity) raw
    calc
      _ ≤ ‖holBand Ψ (line x t)‖^2 * (1+|t|)^2 := by
        gcongr
        nlinarith [sq_abs t,abs_nonneg t]
      _ ≤ C^2 := by nlinarith only [sq]
  obtain ⟨ψ,hrep,e₁,e₂⟩ := hardy_column_of_closedStrip_majorant hab hol.differentiableOn hol.continuous.continuousOn
    (integrable_inv_one_add_sq.const_mul (C^2)) major
  obtain ⟨v,hv,v₁,v₂⟩ := appendixBand_fourier_representation B
  have l : ⇑(hardyTraceIsometry hab ψ).ofLp.1 =ᵐ[volume] h.1 := B.lineα ▸ e₁
  have r : ⇑(hardyTraceIsometry hab ψ).ofLp.2 =ᵐ[volume] h.2 := B.lineβ ▸ e₂
  have eqv : hardyTraceIsometry hab ψ = v := WithLp.ofLp_injective 2 (Prod.ext
    (Lp.ext (l.trans v₁.symm)) (Lp.ext (r.trans v₂.symm)))
  refine ⟨ψ,?_,l,r,hrep⟩
  change hardyTraceIsometry hab ψ ∈ contourFourierBand Ξ
  rwa [eqv]

/-- The boundary traces alone, in the original Hardy Fourier band. -/
theorem appendixBand_original_trace {a b Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (hab : a<b) (B : AppendixBand a b Ξ Ψ h) :
    ∃ ψ : ConditionalGoldbach.HardySpace a b, ψ ∈ originalHardyFourierBand hab Ξ ∧
      ⇑(hardyTraceIsometry hab ψ).ofLp.1 =ᵐ[volume] h.1 ∧ ⇑(hardyTraceIsometry hab ψ).ofLp.2 =ᵐ[volume] h.2 := by
  obtain ⟨ψ,hψ,l,r,_⟩ := appendixBand_original_representation hab B
  exact ⟨ψ,hψ,l,r⟩

/-- Matrix-element agreement with the original Li–Liu operator, with all
kernel growth and representation inputs discharged at the chosen modulus. -/
theorem original_residual_trace_inner {N : ℕ} [NeZero N] (hN : 4≤N) {a : ℝ} (ha0 : 0<a) (ha : a<beta)
    (ψ χ : ConditionalGoldbach.HardySpace a beta) :
    inner ℂ (residualOperator ha N ψ) χ = inner ℂ
      (residualContourOperator (β := beta) N ha0 (by norm_num [beta]) (ha.trans (by norm_num [beta])) (by norm_num [beta])
        (hardyTraceIsometry ha ψ)) (hardyTraceIsometry ha χ) := by
  have grh := GoldbachSpectral435.Unconditional.local_GRH N
  obtain ⟨l,z,lp,zp,hl,hz⟩ := arithmeticKernel_growth_inputs_at a N ha0 hN grh ha
  obtain ⟨hK,cols⟩ := weightedKernel_inputs_of_growth_at a N ha0 hN grh ha l z lp zp hl hz
  let B := boundaryKernelOperator a beta (weightedKernel N) hK
  have native := kernelOperator_eq_boundaryCompression ha N (weightedKernel N) (weightedKernel_hermitian N) hK cols
  have into := boundaryKernelOperator_range_hardy ha _ (weightedKernel_hermitian N) hK cols
  rw [residualOperator,native,original_boundary_realization ha0 ha hK]
  exact ((hardyTraceIsometry ha).inner_map_map _ χ).symm.trans
    (congrArg (fun v => inner ℂ v (hardyTraceIsometry ha χ))
      (hardyBoundaryCompression_trace ha B (fun v => into (hardyTraceIsometry ha v)) ψ))

/-- For the original operator on its own Hardy space, the closed-band
compression is zero exactly when the physical bandwidth is at most N/2. -/
theorem original_residual_compression_zero_iff_half {N : ℕ} [NeZero N] (hN : 4≤N)
    {a Ξ : ℝ} (ha0 : 0<a) (ha : a<beta) (hΞ : 0≤Ξ) :
    (originalHardyFourierBand ha Ξ).orthogonalProjectionOnto.comp
      ((residualOperator ha N).comp (originalHardyFourierBand ha Ξ).subtypeL) = 0 ↔
      Real.exp Ξ ≤ (N:ℝ)/2 := by
  let H := originalHardyFourierBand ha Ξ
  let J := hardyTraceIsometry ha
  let b0 : 0<beta := by norm_num [beta]
  let b2 : beta<1/2 := by norm_num [beta]
  let a2 := ha.trans b2
  let C := H.orthogonalProjectionOnto.comp ((residualOperator ha N).comp H.subtypeL)
  change C = 0 ↔ _
  have eval (x : H) (h : ContourFun) (l : ⇑(J x).ofLp.1 =ᵐ[volume] h.1)
      (r : ⇑(J x).ofLp.2 =ᵐ[volume] h.2) :
      inner ℂ (C x) x = TquadForm N (KNc N) a beta h :=
    (H.inner_orthogonalProjectionOnto_eq_of_mem_right x (residualOperator ha N x)).trans
      ((original_residual_trace_inner hN ha0 ha x x).trans
        (residualContourOperator_matrix ha0 b0 a2 b2 (J x) (J x) h h l r l r))
  constructor
  · intro hz
    apply le_of_not_gt
    intro wide
    obtain ⟨Ψ,h,B,nonzero⟩ := exists_nonzero_residual_above_half (by omega : 2≤N)
      ha0 b0 a2 b2 ha.ne wide
    obtain ⟨ψ,hit,l,r⟩ := appendixBand_original_trace ha B
    have val := eval ⟨ψ,hit⟩ h l r
    rw [hz,zero_apply,inner_zero_left] at val
    exact nonzero val.symm
  · intro half
    apply ContinuousLinearMap.coe_injective
    apply (inner_map_self_eq_zero C.toLinearMap).mp
    intro x
    have hv : J x ∈ contourFourierBand Ξ := x.property
    obtain ⟨la,lb⟩ := mem_contourFourierBand.mp hv
    let h : ContourFun := (⇑(J x).ofLp.1,⇑(J x).ofLp.2)
    exact (eval x h .rfl .rfl).trans
      (T_Nc_vanishes_on_closed_fourier_band ha0 b0 a2 b2 hΞ half (J x).ofLp h .rfl .rfl la lb)

end BandCollapse
