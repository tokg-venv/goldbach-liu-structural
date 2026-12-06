import ContourHilbertOperator

/-! # The strip Hardy norm of compact Fourier–Laplace tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

private theorem innerStripWeight_le {α β ε : ℝ} (hε : 0 ≤ ε) (hgap : ε ≤ β-α) (y : ℝ) :
    hardyWeight (α+ε) (β-ε) y ≤ hardyWeight α β y := by
  unfold hardyWeight
  have h₁ : Real.exp (2*(α+ε)*y) = Real.exp (2*α*y)*Real.exp (2*ε*y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₂ : Real.exp (2*β*y) = Real.exp (2*(β-ε)*y)*Real.exp (2*ε*y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h₁,h₂]
  by_cases hy : 0 ≤ y
  · have ha : Real.exp (2*α*y) ≤ Real.exp (2*(β-ε)*y) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) hy)
    have hb : 1 ≤ Real.exp (2*ε*y) := Real.one_le_exp (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · have ha : Real.exp (2*(β-ε)*y) ≤ Real.exp (2*α*y) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (by linarith) (le_of_not_ge hy))
    have hb : Real.exp (2*ε*y) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hy))
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

private theorem profile_line_memLp {Ξ : ℝ} {p : ℝ → ℂ} (hp : AppendixProfile Ξ p) (σ : ℝ) :
    MemLp (fun t => UH p (onLine σ t)) 2 volume := by
  have hm : MemLp p 2 (volume : Measure ℝ) := hp.smooth.continuous.memLp_of_hasCompactSupport hp.compact
  simpa only [holBand_appendixDensity_eq_UH] using
    (memLp_congr_ae (bandLineL2_ae (σ := σ) (hm.toLp _) hm.coeFn_toLp
      (Eventually.of_forall hp.support))).1 (Lp.memLp _)

/-- For a smooth compact spectral profile the two interior line norms
approach the boundary norms and their supremum is the exact boundary sum. -/
theorem hardyStrip_profile_norm {α β Ξ : ℝ} {p : ℝ → ℂ} (hab : α < β) (hΞ : 0 ≤ Ξ)
    (hp : AppendixProfile Ξ p) :
    HardyStrip α β (UH p) ∧ hardyNormSq α β (UH p) = ∫ y, ‖p y‖^2 * hardyWeight α β y := by
  let F := fun ε y : ℝ => ‖p y‖^2 * hardyWeight (α+ε) (β-ε) y
  have hpcont := hp.smooth.continuous
  have hcont : Continuous F.uncurry := by
    dsimp [F,Function.uncurry,hardyWeight]
    fun_prop
  have hsup (ε x : ℝ) (hx : x ∉ tsupport p) : F ε x = 0 := by simp [F,image_eq_zero_of_notMem_tsupport hx]
  have hi (ε : ℝ) : Integrable (F ε) := (hcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hp.compact (hsup ε))
  let E := fun ε => ∫ y, F ε y
  have hE : Continuous E := by
    have he : E = fun ε => ∫ y in tsupport p, F ε y := funext fun ε =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hsup ε)).symm
    rw [he]; exact continuous_parametric_integral_of_continuous hcont hp.compact
  have hind (ε : ℝ) : hardyInteriorEnergy α β ε (UH p) = E ε := by
    have ln (σ : ℝ) : Integrable (fun t : ℝ => ‖UH p ((σ:ℂ)+t*Complex.I)‖^2) :=
      (profile_line_memLp hp σ).integrable_norm_pow (p := 2) (by decide)
    have hs (σ : ℝ) : Integrable (fun y => ‖p y‖^2 * Real.exp (2*σ*y)) := by
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      apply HasCompactSupport.intro hp.compact
      intro x hx; simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hardyInteriorEnergy,integral_add (ln (α+ε)) (ln (β-ε)),hardy_isometry hp.smooth hp.compact,
      hardy_isometry hp.smooth hp.compact,← integral_add (hs _) (hs _)]
    simp [E,F,hardyWeight,mul_add]
  have hb (ε : ℝ) (hpε : 0 < ε) (hε : ε < (β-α)/2) : E ε ≤ E 0 := by
    apply integral_mono (hi _) (hi _)
    intro y
    simpa only [F,add_zero,sub_zero] using mul_le_mul_of_nonneg_left
      (innerStripWeight_le hpε.le (by linarith : ε ≤ β-α) y) (sq_nonneg ‖p y‖)
  have hdiff := UH_differentiable hΞ hp.smooth.continuous
    (hp.smooth.continuous.integrable_of_hasCompactSupport hp.compact) hp.support
  refine ⟨⟨hab,hdiff.differentiableOn,E 0,fun ε hpε hε =>
    ⟨profile_line_memLp hp _,profile_line_memLp hp _,(hind ε).trans_le (hb ε hpε hε)⟩⟩,?_⟩
  have ht : hardyNormSq α β (UH p) = E 0 := by
    unfold hardyNormSq
    let S := {v : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < (β-α)/2 ∧ v = hardyInteriorEnergy α β ε (UH p)}
    have bdd : ∀ q ∈ S, q ≤ E 0 := by
      rintro q ⟨ε,h,hh,rfl⟩; rw [hind]; exact hb ε h hh
    apply le_antisymm
    · exact csSup_le ⟨_,(β-α)/4,by linarith,by linarith,rfl⟩ bdd
    · apply le_of_tendsto (hE.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (β-α)/2)] with ε hε
      exact le_csSup (s := S) ⟨_,bdd⟩ ⟨ε,hε.1,hε.2,(hind ε).symm⟩
  simpa only [E,F,add_zero,sub_zero] using ht

/-- The exact physical energy is the Hardy strip norm from (5.1) of the
Riesz test, with the supremum taken over all interior line pairs. -/
theorem hardyStrip_rieszWindow_norm {N α β a b : ℝ} {φ : ℝ → ℝ} (hN : 0 < N) (ha : 0 < a)
    (hab : α < β) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    let p := fun y => (rieszAngularProfile N α β φ y : ℂ)
    HardyStrip α β (UH p) ∧ hardyNormSq α β (UH p) = (1/(2*Real.pi)) *
      ∫ u in Set.Ioi (0:ℝ), (N*u)^(2*α)*u^3/(1+(N*u)^(-2*(β-α))) *
        (deriv (fun x => φ x/Real.sqrt x) u)^2 := by
  obtain ⟨B,hB,H⟩ := exists_riesz_window_band (α := α) (β := β) hN ha hab.ne hφ hs
  obtain ⟨hp,_⟩ := H B le_rfl
  obtain ⟨hmem,hn⟩ := hardyStrip_profile_norm hab hB hp
  refine ⟨hmem,hn.trans ?_⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using riesz_weighted_norm_eq_energy
    (α := α) (β := β) hN hφ

/-- Boundary vectors of strip Hardy functions, using almost-everywhere
interior limits towards each edge. Their closed linear span carries the
two-line L² norm. -/
def hardyBoundarySpace (α β : ℝ) : Submodule ℂ ContourHilbert :=
  (Submodule.span ℂ {v : ContourHilbert | ∃ h : ℂ → ℂ, HardyStrip α β h ∧
    (∀ᵐ t : ℝ ∂volume, Tendsto (fun x => h (onLine x t)) (𝓝[>] α) (𝓝 (v.ofLp.1 t))) ∧
    (∀ᵐ t : ℝ ∂volume, Tendsto (fun x => h (onLine x t)) (𝓝[<] β) (𝓝 (v.ofLp.2 t)))}).topologicalClosure

instance (α β : ℝ) : CompleteSpace (hardyBoundarySpace α β) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Compress the actual continued contour operator to the Hardy boundary
data on the strip. -/
def hardyResidualOperator (N : ℕ) [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    hardyBoundarySpace α β →L[ℂ] hardyBoundarySpace α β :=
  let H := hardyBoundarySpace α β
  H.orthogonalProjectionOnto.comp ((residualContourOperator N hα hβ hα' hβ').comp H.subtypeL)

private theorem hardyBoundarySpace_mem_profile {α β Ξ : ℝ} {p : ℝ → ℂ} (hab : α < β)
    (hΞ : 0 ≤ Ξ) (hp : AppendixProfile Ξ p) {v : ContourHilbert}
    (ha : ⇑v.ofLp.1 =ᵐ[volume] fun t => UH p (onLine α t))
    (hb : ⇑v.ofLp.2 =ᵐ[volume] fun t => UH p (onLine β t)) : v ∈ hardyBoundarySpace α β := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  have hc := (UH_differentiable hΞ hp.smooth.continuous
    (hp.smooth.continuous.integrable_of_hasCompactSupport hp.compact) hp.support).continuous
  have hline (t : ℝ) : Continuous (fun x => UH p (onLine x t)) := hc.comp (by unfold onLine; fun_prop)
  refine ⟨UH p,(hardyStrip_profile_norm hab hΞ hp).1,?_,?_⟩
  · filter_upwards [ha] with t ht
    rw [ht]; exact (hline t).continuousAt.continuousWithinAt
  · filter_upwards [hb] with t ht
    rw [ht]; exact (hline t).continuousAt.continuousWithinAt

/-- Numerical testing inequality for smooth separated windows on the
Hardy compression. Both test vectors are actual boundary traces. -/
theorem arithmetic_model_le_hardy_opNorm {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ} {f g : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α < β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    |lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) (⌈bf+bg⌉₊-1) f g -
      modelSum N (⌈bf+bg⌉₊-1) (fun j => Jfun f g j)| ≤
      ‖hardyResidualOperator N hα hβ hα' hβ'‖ *
        Real.sqrt (rieszWindowEnergy N α β g) * Real.sqrt (rieszWindowEnergy N α β f) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hag := ha.trans (hfa.trans_lt hsep)
  obtain ⟨v,hv₁,hv₂,hv⟩ := exists_riesz_contour_vector hn ha hab.ne hf hsf
  obtain ⟨w,hw₁,hw₂,hw⟩ := exists_riesz_contour_vector hn hag hab.ne hg hsg
  change ‖v‖^2 = rieszWindowEnergy N α β f at hv
  change ‖w‖^2 = rieszWindowEnergy N α β g at hw
  obtain ⟨A,hA,hp⟩ := exists_riesz_window_band hn ha hab.ne hf hsf
  obtain ⟨B,hB,hq⟩ := exists_riesz_window_band hn hag hab.ne hg hsg
  let V : hardyBoundarySpace α β := ⟨v,hardyBoundarySpace_mem_profile hab hA (hp A le_rfl).1 hv₁ hv₂⟩
  let W : hardyBoundarySpace α β := ⟨w,hardyBoundarySpace_mem_profile hab hB (hq B le_rfl).1 hw₁ hw₂⟩
  let T := residualContourOperator N hα hβ hα' hβ'
  have he := (residualContourOperator_matrix hα hβ hα' hβ' v w (_,_) (_,_) hv₁ hv₂ hw₁ hw₂).trans
    (riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab.ne ha hfa hsep hgb hf hg hsf hsg)
  have h := norm_inner_le_compression T (hardyBoundarySpace α β) V W
  change ‖inner ℂ (T w) v‖ ≤ ‖hardyResidualOperator N hα hβ hα' hβ'‖ * ‖w‖ * ‖v‖ at h
  change inner ℂ (T w) v = _ at he
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  rwa [← hv,← hw,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end BandCollapse
