import RieszWindowShifts
import RieszDirichletEnergy
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The residual operator and variational test on the two-line Hilbert space -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The two independent boundary L² classes with the sum-of-squares norm. -/
abbrev ContourHilbert := WithLp 2 ContourSpace

private abbrev BoundaryLine := Lp ℂ 2 (volume : Measure ℝ)

private def Represents (v : ContourHilbert) (f : ContourFun) : Prop :=
  ⇑v.ofLp.1 =ᵐ[volume] f.1 ∧ ⇑v.ofLp.2 =ᵐ[volume] f.2

private theorem exists_residual_operator {N : ℕ} [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    ∃ T : ContourHilbert →L[ℂ] ContourHilbert, ∀ (v w : ContourHilbert) (f g : ContourFun),
      Represents v f → Represents w g →
        inner ℂ (T w) v = contourMatrix (kernel N (KNc N)) α β f g := by
  obtain ⟨A,hA⟩ := exists_line_kernel_operator (memLp_residualKernel_two (N := N) hα hα hα' hα')
  obtain ⟨B,hB⟩ := exists_line_kernel_operator (memLp_residualKernel_two (N := N) hα hβ hα' hβ')
  obtain ⟨C,hC⟩ := exists_line_kernel_operator (memLp_residualKernel_two (N := N) hβ hα hβ' hα')
  obtain ⟨D,hD⟩ := exists_line_kernel_operator (memLp_residualKernel_two (N := N) hβ hβ hβ' hβ')
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ BoundaryLine BoundaryLine
  let p := ContinuousLinearMap.fst ℂ BoundaryLine BoundaryLine
  let q := ContinuousLinearMap.snd ℂ BoundaryLine BoundaryLine
  let L := ((A.comp p + B.comp q).prod (C.comp p + D.comp q))
  refine ⟨e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap),?_⟩
  intro v w f g hf hg
  have aa := hA _ _ hf.1 hg.1
  have ab := hB _ _ hf.1 hg.2
  have ba := hC _ _ hf.2 hg.1
  have bb := hD _ _ hf.2 hg.2
  change inner ℂ (A w.ofLp.1+B w.ofLp.2) v.ofLp.1 + inner ℂ (C w.ofLp.1+D w.ofLp.2) v.ofLp.2 = _
  simp only [inner_add_left,contourMatrix,TapplyKernel,map_add,add_mul,aa.2,ab.2,ba.2,bb.2,
    integral_add aa.1 ab.1,integral_add ba.1 bb.1]

/-- The bounded operator defined by the continued residual kernel, on the
Hilbert direct sum of the two boundary lines. -/
def residualContourOperator (N : ℕ) [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    ContourHilbert →L[ℂ] ContourHilbert := (exists_residual_operator (N := N) hα hβ hα' hβ').choose

theorem residualContourOperator_matrix {N : ℕ} [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (v w : ContourHilbert) (f g : ContourFun)
    (hf₁ : ⇑v.ofLp.1 =ᵐ[volume] f.1) (hf₂ : ⇑v.ofLp.2 =ᵐ[volume] f.2)
    (hg₁ : ⇑w.ofLp.1 =ᵐ[volume] g.1) (hg₂ : ⇑w.ofLp.2 =ᵐ[volume] g.2) :
    inner ℂ (residualContourOperator N hα hβ hα' hβ' w) v =
      contourMatrix (kernel N (KNc N)) α β f g :=
  (exists_residual_operator (N := N) hα hβ hα' hβ').choose_spec v w f g ⟨hf₁,hf₂⟩ ⟨hg₁,hg₂⟩

/-- The trace vector of the explicitly reconstructed Riesz window, with its
physical Dirichlet energy for the exact two-line Hardy weight. -/
theorem exists_riesz_contour_vector {N α β a b : ℝ} {φ : ℝ → ℝ} (hN : 0 < N) (ha : 0 < a)
    (hab : α ≠ β) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    let p := fun y => (rieszAngularProfile N α β φ y:ℂ)
    ∃ v : ContourHilbert, (⇑v.ofLp.1 =ᵐ[volume] fun t => UH p (onLine α t)) ∧
      (⇑v.ofLp.2 =ᵐ[volume] fun t => UH p (onLine β t)) ∧
      ‖v‖^2 = (1/(2*Real.pi)) * ∫ u in Set.Ioi (0:ℝ), (N*u)^(2*α)*u^3 /
        (1+(N*u)^(-2*(β-α))) * (deriv (fun x : ℝ => φ x/Real.sqrt x) u)^2 := by
  dsimp only
  let p := fun y => (rieszAngularProfile N α β φ y:ℂ)
  obtain ⟨B,_,H⟩ := exists_riesz_window_band hN ha hab hφ hs
  obtain ⟨hp,_⟩ := H B le_rfl
  have hmem : MemLp p 2 (volume : Measure ℝ) := hp.smooth.continuous.memLp_of_hasCompactSupport hp.compact
  let L := fun σ => bandLineL2 B σ (hmem.toLp _)
  have he (σ : ℝ) : ⇑(L σ) =ᵐ[volume] fun t => UH p (onLine σ t) := by
    simpa only [holBand_appendixDensity_eq_UH] using
      (bandLineL2_ae (σ := σ) (hmem.toLp _) hmem.coeFn_toLp (Filter.Eventually.of_forall hp.support))
  refine ⟨WithLp.toLp 2 (L α,L β),he α,he β,?_⟩
  have sq (σ : ℝ) : ‖L σ‖^2 = ∫ t, ‖UH p (onLine σ t)‖^2 := by
    rw [norm_Lp_two_sq_eq_integral]; apply integral_congr_ae
    filter_upwards [he σ] with t ht; rw [ht]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖L α‖^2+‖L β‖^2 = _
  rw [sq,sq]
  exact riesz_contour_norm_eq_energy hN ha hφ hs

/-- The square of the norm of a physical test window. -/
def rieszWindowEnergy (N α β : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1/(2*Real.pi)) * ∫ u in Set.Ioi (0:ℝ), (N*u)^(2*α)*u^3 /
    (1+(N*u)^(-2*(β-α))) * (deriv (fun x : ℝ => φ x/Real.sqrt x) u)^2

/-- For a closed test subspace, orthogonal compression preserves all matrix
elements with both test vectors in that subspace. -/
theorem norm_inner_le_compression (T : ContourHilbert →L[ℂ] ContourHilbert)
    (H : Submodule ℂ ContourHilbert) [H.HasOrthogonalProjection] (v w : H) :
    ‖inner ℂ (T w) (v : ContourHilbert)‖ ≤
      ‖H.orthogonalProjectionOnto.comp (T.comp H.subtypeL)‖ * ‖w‖ * ‖v‖ := by
  let S := H.orthogonalProjectionOnto.comp (T.comp H.subtypeL)
  have he : inner ℂ (S w) v = inner ℂ (T w) (v:ContourHilbert) :=
    H.inner_orthogonalProjectionOnto_eq_of_mem_right v (T w)
  rw [← he]
  exact (norm_inner_le_norm (S w) v).trans (mul_le_mul_of_nonneg_right (S.le_opNorm w) (norm_nonneg _))

/-- A lower-bound test on the actual continued operator. All quantities on
the window side are the signed finite sums of Theorem 6.1 or one-dimensional
Dirichlet energies. The estimate also holds for zero windows. -/
theorem arithmetic_model_le_residual_opNorm {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ} {f g : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    |lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) (⌈bf+bg⌉₊-1) f g -
      modelSum N (⌈bf+bg⌉₊-1) (fun j => Jfun f g j)| ≤
      ‖residualContourOperator N hα hβ hα' hβ'‖ *
        Real.sqrt (rieszWindowEnergy N α β g) * Real.sqrt (rieszWindowEnergy N α β f) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨v,hv₁,hv₂,hv⟩ := exists_riesz_contour_vector hn ha hab hf hsf
  obtain ⟨w,hw₁,hw₂,hw⟩ := exists_riesz_contour_vector hn (ha.trans (hfa.trans_lt hsep)) hab hg hsg
  change ‖v‖^2 = rieszWindowEnergy N α β f at hv
  change ‖w‖^2 = rieszWindowEnergy N α β g at hw
  have he := (residualContourOperator_matrix hα hβ hα' hβ' v w (_,_) (_,_) hv₁ hv₂ hw₁ hw₂).trans
    (riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab ha hfa hsep hgb hf hg hsf hsg)
  let T := residualContourOperator N hα hβ hα' hβ'
  have h := (norm_inner_le_norm (𝕜 := ℂ) (T w) v).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm w) (norm_nonneg v))
  change inner ℂ (T w) v = _ at he
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  rwa [← hv,← hw,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

/-- With an extra division by N, even the upper endpoints of all three
outward-rounded script quotients are strictly below the corresponding
outward-rounded lower endpoints for delta. These are exact rational comparisons. -/
theorem rescaled_script_endpoints_lt_delta_endpoints :
    (0.195586922057:ℝ)/90014 < 0.147566609083 ∧
    (0.168100329000:ℝ)/90026 < 0.147559360001 ∧
    (0.198799375954:ℝ)/40022 < 0.198146863703 := by norm_num

end BandCollapse
