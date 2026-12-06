import SectionSevenOriginalNorm

/-! # Exact norm of the Section 7 Hardy compression -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ConditionalGoldbach Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace BandCollapse

/-- Each column has a representative holomorphic up to both boundary lines.
Its literal restrictions give a vector in the project's closed Hardy subspace. -/
private theorem weighted_column_in_hardy {N : ℕ} [NeZero N] {a : ℝ} (ha0 : 0<a) (ha : a<beta)
    (hN : 4≤N) {s : ℂ} (hs : s.re ∈ Icc a beta) (g : HardySpace a beta)
    (rep : ∀ z ∈ ConditionalGoldbach.strip a beta, fourierLaplace g z = weightedKernel N z s)
    (left : (boundaryTraces ha g).1 =ᵐ[volume] fun t => weightedKernel N (line a t) s)
    (right : (boundaryTraces ha g).2 =ᵐ[volume] fun t => weightedKernel N (line beta t) s) :
    hardyTraceIsometry ha g ∈ hardyBoundarySpace a beta := by
  have grh := GoldbachSpectral435.Unconditional.local_GRH N
  have regular := weightedKernel_closed_column_regular_at a N ha0 hN grh s hs
  have line_eq {x : ℝ} (hx : x ∈ Ioo a beta) : (fun t => fourierLaplace g (line x t)) =
      fun t => weightedKernel N (line x t) s :=
    funext fun t => rep _ (by simpa [ConditionalGoldbach.strip,line] using hx)
  have raw := (lemma_5_2_forward a beta ha g).1
  obtain ⟨C,bound⟩ := raw.2
  have stripK : HardyStrip a beta (fun z => weightedKernel N z s) := by
    refine ⟨ha, regular.1, C, ?_⟩
    intro ε hp hε
    have x : a+ε ∈ Ioo a beta := ⟨by linarith,by linarith⟩
    have y : beta-ε ∈ Ioo a beta := ⟨by linarith,by linarith⟩
    have lx := interiorLine_memLp ha x g
    have ly := interiorLine_memLp ha y g
    rw [line_eq x] at lx
    rw [line_eq y] at ly
    refine ⟨lx, ly, ?_⟩
    have b := (bound ε hp hε).2
    change (∫ t : ℝ, ‖weightedKernel N (line (a+ε) t) s‖^2 + ‖weightedKernel N (line (beta-ε) t) s‖^2) ≤ C
    simpa only [← congrFun (line_eq x), ← congrFun (line_eq y)] using b
  have edge (x : ℝ) (hx : x ∈ Icc a beta) (t : ℝ) :
      ContinuousAt (fun y => weightedKernel N (line y t) s) x := by
    have hz : (line x t).re ∈ Icc a beta := by simpa [line] using hx
    have edgeK : ContinuousAt (fun w : ℂ => weightedKernel N w s) (line x t) :=
      (weightedKernel_column_differentiableAt N (by omega) grh (line x t) s
        (closed_strip_subset_at ha0 ⟨hz.1,hz.2,hs.1,hs.2⟩)).continuousAt
    have path : ContinuousAt (fun y : ℝ => line y t) x := by unfold line; fun_prop
    exact ContinuousAt.comp (f:=fun y : ℝ => line y t) edgeK path
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨fun z => weightedKernel N z s, stripK, ?_, ?_⟩
  · filter_upwards [left] with t ht
    change Tendsto _ _ (𝓝 ((boundaryTraces ha g).1 t))
    rw [ht]
    exact (edge a ⟨le_rfl,ha.le⟩ t).continuousWithinAt
  · filter_upwards [right] with t ht
    change Tendsto _ _ (𝓝 ((boundaryTraces ha g).2 t))
    rw [ht]
    exact (edge beta ⟨ha.le,le_rfl⟩ t).continuousWithinAt

private theorem weighted_boundary_kills_orthogonal {N : ℕ} [NeZero N] {a : ℝ} (ha0 : 0<a)
    (ha : a<beta) (hN : 4≤N)
    (hK : ∀ x ∈ ({a,beta} : Finset ℝ), ∀ y ∈ ({a,beta} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => weightedKernel N (line x p.1) (line y p.2)) 2 volume)
    (cols : HasHardyKernelColumns ha (weightedKernel N)) (f : HardyBoundarySpace)
    (hf : f ∈ (hardyBoundarySpace a beta)ᗮ) :
    boundaryKernelOperator a beta (weightedKernel N) hK f = 0 := by
  let K := weightedKernel N
  have row (x : ℝ) (hx : x ∈ Icc a beta) (t : ℝ) :
      (∫ u, K (line x t) (line a u)*f.fst u) + (∫ u, K (line x t) (line beta u)*f.snd u) = 0 := by
    have xs : (line x t).re ∈ Icc a beta := by simpa [line] using hx
    obtain ⟨g,rep,left,right⟩ := cols (line x t) xs
    rw [← hardyBoundary_inner_column ha K (weightedKernel_hermitian N) g (line x t) left right f]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (weighted_column_in_hardy ha0 ha hN xs g rep left right)
  obtain ⟨left,right⟩ := boundaryKernelOperator_coeFn a beta K hK f
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [left,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht hz
    exact ht.trans ((row a ⟨le_rfl,ha.le⟩ t).trans hz.symm)
  · apply Lp.ext
    filter_upwards [right,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht hz
    exact ht.trans ((row beta ⟨ha.le,le_rfl⟩ t).trans hz.symm)

/-- Compressing a self-adjoint operator that vanishes on the orthogonal
complement of a closed subspace preserves its full operator norm. -/
private theorem full_norm_le_compression (H : Submodule ℂ ContourHilbert) [CompleteSpace H]
    (closedH : IsClosed (H : Set ContourHilbert))
    (B : ContourHilbert →L[ℂ] ContourHilbert) (sym : B.IsSymmetric)
    (kills : ∀ v ∈ Hᗮ, B v = 0) :
    ‖B‖ ≤ ‖H.orthogonalProjectionOnto.comp (B.comp H.subtypeL)‖ := by
  let C := H.orthogonalProjectionOnto.comp (B.comp H.subtypeL)
  have into (v : ContourHilbert) : B v ∈ H := by
    rw [← closedH.submodule_topologicalClosure_eq,
      ← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro u hu
    calc
      _ = inner ℂ (B u) v := (sym u v).symm
      _ = 0 := by rw [kills u hu,inner_zero_left]
  change ‖B‖ ≤ ‖C‖
  apply B.opNorm_le_bound (norm_nonneg C)
  intro v
  let y := H.orthogonalProjectionOnto v
  have hv := kills _ (Submodule.sub_starProjection_mem_orthogonal (K:=H) v)
  rw [map_sub,sub_eq_zero] at hv
  have eq : ((C y : H) : ContourHilbert) = B y :=
    Submodule.starProjection_eq_self_iff.mpr (into y)
  calc
    ‖B v‖ = ‖B y‖ := congrArg norm hv
    _ = ‖C y‖ := (congrArg norm eq.symm)
    _ ≤ _ := (C.le_opNorm y).trans (mul_le_mul_of_nonneg_left (H.norm_orthogonalProjectionOnto_apply_le v) (norm_nonneg C))

/-- The norm tested in Section 7 equals the original Li–Liu operator norm
at every eligible pair of physical lines. -/
theorem sectionSevenOperatorNorm_eq_original {N : ℕ} [NeZero N] (hN : 4≤N) (hg : 8<Real.log (N:ℝ)) :
    sectionSevenOperatorNorm N hg = ‖residualOperator (a:=alpha N) (by
      change 1/Real.log (N:ℝ)<1/8
      exact one_div_lt_one_div_of_lt (by norm_num) hg) N‖ := by
  apply le_antisymm (sectionSevenOperatorNorm_le_original hN hg)
  let a := alpha N
  have h0 : 0<a := one_div_pos.mpr (by linarith)
  have ha : a<beta := one_div_lt_one_div_of_lt (by norm_num) hg
  have b0 : 0<beta := by norm_num [beta]
  have b2 : beta<1/2 := by norm_num [beta]
  have grh := GoldbachSpectral435.Unconditional.local_GRH N
  obtain ⟨l,z,lp,zp,hl,hz⟩ := arithmeticKernel_growth_inputs_at a N h0 hN grh ha
  obtain ⟨hK,cols⟩ := weightedKernel_inputs_of_growth_at a N h0 hN grh ha l z lp zp hl hz
  let B := boundaryKernelOperator a beta (weightedKernel N) hK
  have native := kernelOperator_eq_boundaryCompression ha N (weightedKernel N) (weightedKernel_hermitian N) hK cols
  have rangeB := boundaryKernelOperator_range_hardy ha _ (weightedKernel_hermitian N) hK cols
  have bound : ‖hardyBoundaryCompression ha B‖ ≤ ‖B‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ψ
    let J := hardyTraceIsometry ha
    have tr := hardyBoundaryCompression_trace ha B (fun v => rangeB (J v)) ψ
    calc
      ‖hardyBoundaryCompression ha B ψ‖ = ‖J (hardyBoundaryCompression ha B ψ)‖ := (J.norm_map _).symm
      _ = ‖B (J ψ)‖ := congrArg norm tr
      _ ≤ _ := (B.le_opNorm (J ψ)).trans_eq (by rw [J.norm_map])
  have proj := full_norm_le_compression (hardyBoundarySpace a beta) (Submodule.isClosed_topologicalClosure _) B
    (boundaryKernelOperator_isSelfAdjoint a beta _ hK (fun x _ y _ t u =>
      weightedKernel_hermitian N (line y u) (line x t))).isSymmetric
    (weighted_boundary_kills_orthogonal h0 ha hN hK cols)
  change ‖kernelOperator ha N (weightedKernel N)‖ ≤ ‖hardyResidualOperator N h0 b0 (ha.trans b2) b2‖
  rw [native]
  apply bound.trans
  dsimp only [hardyResidualOperator]
  rw [original_boundary_realization h0 ha hK]
  exact proj

/-- Existence of a Li–Liu width is exactly uniform decay of the Section 7
operator norm relative to the singular series, on all sufficiently large
even moduli. Both the norm and the singular series here use project definitions. -/
theorem liLiu_some_S_iff_sectionSeven_norm_decay :
    (∃ h, HypothesisS h) ↔ ∀ ε : ℝ, 0<ε → EvenEventually (fun N =>
      ∀ (_ : NeZero N) (hg : 8<Real.log (N:ℝ)), sectionSevenOperatorNorm N hg ≤ ε*singularSeries N) := by
  rw [GoldbachSpectral435.some_actual_S_iff]
  constructor
  · intro dec ε ep
    obtain ⟨L, valid⟩ := (dec ε ep).and evenEventually_large
    refine ⟨L,fun N hn even inst hg => ?_⟩
    obtain ⟨bound, large⟩ := valid N hn even
    obtain ⟨four,_,ha⟩ := large_parameters large
    rw [GoldbachSpectral435.eligibleNorm_spec N ha (GoldbachSpectral435.Unconditional.local_GRH N)] at bound
    rwa [sectionSevenOperatorNorm_eq_original four hg, singularSeries_eq_original]
  · intro dec ε ep
    obtain ⟨L,valid⟩ := (dec ε ep).and evenEventually_large
    refine ⟨L,fun N hn even => ?_⟩
    obtain ⟨bound,large⟩ := valid N hn even
    obtain ⟨four,_,ha⟩ := large_parameters large
    let inst : NeZero N := ⟨by omega⟩
    have lg : 10<Real.log (N:ℝ) := by simpa using Real.log_lt_log (Real.exp_pos 10) large
    have hg : 8<Real.log (N:ℝ) := by linarith
    have test := bound inst hg
    rw [sectionSevenOperatorNorm_eq_original four hg,singularSeries_eq_original] at test
    rwa [GoldbachSpectral435.eligibleNorm_spec N ha (GoldbachSpectral435.Unconditional.local_GRH N)]

end BandCollapse
