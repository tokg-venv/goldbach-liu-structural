import SectionSevenKernelAgreement
import CertificateWitnessBound

/-! # The Section 7 test bounds the original Li–Liu residual norm -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace BandCollapse

/-- The continued contour kernel has the same two-line operator as the original Li–Liu kernel. -/
theorem original_boundary_realization {N : ℕ} [NeZero N] {a : ℝ}
    (h0 : 0<a) (ha : a<beta)
    (hK : ∀ x ∈ ({a,beta} : Finset ℝ), ∀ y ∈ ({a,beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => weightedKernel N (line x p.1) (line y p.2)) 2 volume) :
    residualContourOperator (β:=beta) N h0 (by norm_num [beta]) (ha.trans (by norm_num [beta])) (by norm_num [beta])
      = boundaryKernelOperator a beta (weightedKernel N) hK := by
  have b0 : 0<beta := by norm_num [beta]
  have b2 : beta<1/2 := by norm_num [beta]
  have a2 := ha.trans b2
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro v
  let f : ContourFun := (⇑v.ofLp.1,⇑v.ofLp.2)
  let g : ContourFun := (⇑w.ofLp.1,⇑w.ofLp.2)
  rw [residualContourOperator_matrix h0 b0 a2 b2 v w f g .rfl .rfl .rfl .rfl]
  let B := boundaryKernelOperator a beta (weightedKernel N) hK
  have rows := boundaryKernelOperator_coeFn a beta (weightedKernel N) hK w
  have col (x : ℝ) (xp : 0<x) (xh : x<1/2) (y : ℝ) (yp : 0<y) (yh : y<1/2) (t u : ℝ) :
      kernel N (KNc N) (onLine x t) (onLine y u) = weightedKernel N (line x t) (line y u) := by
    exact residualKernel_eq_original (by simpa [onLine] using xp) (by simpa [onLine] using xh)
      (by simpa [onLine] using yp) (by simpa [onLine] using yh)
  have row (x : ℝ) (xp : 0<x) (xh : x<1/2) (t : ℝ) :
      TapplyKernel (kernel N (KNc N)) a beta (onLine x t) g =
      (∫ u, weightedKernel N (line x t) (line a u)*w.fst u) +
        ∫ u, weightedKernel N (line x t) (line beta u)*w.snd u := by
    simp only [TapplyKernel,col x xp xh a h0 a2,col x xp xh beta b0 b2,g]
    rfl
  change _ = inner ℂ (B w).fst v.fst + inner ℂ (B w).snd v.snd
  rw [L2.inner_def,L2.inner_def,contourMatrix]
  congr 1
  · apply integral_congr_ae
    filter_upwards [rows.1] with t ht
    rw [row a h0 a2,RCLike.inner_apply,show (B w).fst t = _ from ht]
    exact mul_comm _ _
  · apply integral_congr_ae
    filter_upwards [rows.2] with t ht
    rw [row beta b0 b2,RCLike.inner_apply,show (B w).snd t = _ from ht]
    exact mul_comm _ _

/-- The original kernel maps all boundary data into Hardy traces and kills
their orthogonal complement; taking its norm on Hardy space loses nothing. -/
private theorem original_full_norm_le {a : ℝ} (ha : a<beta)
    (B : HardyBoundarySpace →L[ℂ] HardyBoundarySpace)
    (rangeB : ∀ f, B f ∈ Set.range (hardyTraceIsometry ha))
    (kills : ∀ f ∈ (hardyTraceIsometry ha).toLinearMap.rangeᗮ, B f=0) :
    ‖B‖ ≤ ‖hardyBoundaryCompression ha B‖ := by
  let J := hardyTraceIsometry ha
  let A := J.toContinuousLinearMap
  have one : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro ψ
    change ‖J ψ‖ ≤ 1*‖ψ‖
    rw [J.norm_map,one_mul]
  have adj : ‖A.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map A).le.trans one
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let ψ := A.adjoint x
  have orth : x-J ψ ∈ J.toLinearMap.rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v,rfl⟩
    rw [inner_sub_right]
    change inner ℂ (J v) x - inner ℂ (J v) (J ψ) = 0
    rw [J.inner_map_map]
    exact sub_eq_zero.mpr (A.adjoint_inner_right v x).symm
  have hv := kills _ orth
  rw [map_sub,sub_eq_zero] at hv
  have tr := hardyBoundaryCompression_trace ha B (fun v => rangeB (J v)) ψ
  have np : ‖ψ‖ ≤ ‖x‖ := (A.adjoint.le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right adj (norm_nonneg _)).trans_eq (one_mul _))
  calc
    ‖B x‖ = ‖B (J ψ)‖ := congrArg norm hv
    _ = ‖hardyBoundaryCompression ha B ψ‖ := (congrArg norm tr.symm).trans (J.norm_map _)
    _ ≤ _ := ((hardyBoundaryCompression ha B).le_opNorm ψ).trans (mul_le_mul_of_nonneg_left np (norm_nonneg _))

/-- At the physical lines used by the archived windows, their Hardy
compression is bounded by the original Li–Liu norm for the same modulus. -/
theorem sectionSevenOperatorNorm_le_original {N : ℕ} [NeZero N] (hN : 4≤N) (hg : 8<Real.log (N:ℝ)) :
    sectionSevenOperatorNorm N hg ≤ ‖residualOperator (a:=alpha N) (by
      change 1/Real.log (N:ℝ)<1/8
      exact one_div_lt_one_div_of_lt (by norm_num) hg) N‖ := by
  let a := alpha N
  have h0 : 0<a := one_div_pos.mpr (by linarith)
  have ha : a<beta := one_div_lt_one_div_of_lt (by norm_num) hg
  have b0 : 0<beta := by norm_num [beta]
  have b2 : beta<1/2 := by norm_num [beta]
  have grh := GoldbachSpectral435.Unconditional.local_GRH N
  obtain ⟨l,z,lp,zp,hl,hz⟩ := arithmeticKernel_growth_inputs_at a N h0 hN grh ha
  obtain ⟨hK,columns⟩ := weightedKernel_inputs_of_growth_at a N h0 hN grh ha l z lp zp hl hz
  let B := boundaryKernelOperator a beta (weightedKernel N) hK
  have adjointK := weightedKernel_hermitian N
  have full := original_boundary_realization h0 ha hK
  have bound := original_full_norm_le ha B
    (boundaryKernelOperator_range_hardy ha _ adjointK hK columns)
    (boundaryKernelOperator_kills_trace_orthogonal ha _ adjointK hK columns)
  have native := kernelOperator_eq_boundaryCompression ha N (weightedKernel N) adjointK hK columns
  change ‖hardyResidualOperator N h0 b0 (ha.trans b2) b2‖ ≤ ‖kernelOperator ha N (weightedKernel N)‖
  rw [native]
  apply le_trans _ bound
  let H := hardyBoundarySpace a beta
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖H.orthogonalProjectionOnto (residualContourOperator N h0 b0 (ha.trans b2) b2 x)‖ ≤ ‖B‖*‖x‖
  rw [full]
  exact (H.norm_orthogonalProjectionOnto_apply_le _).trans (B.le_opNorm x)

end BandCollapse
