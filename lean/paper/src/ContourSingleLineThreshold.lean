import ContourBandThreshold

/-! # Single-line witnesses for sharpness of the full residual compression -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform
namespace BandCollapse

/-- A smooth common density on two distinct lines can be represented on its
first line alone without changing its K quadratic form or increasing its
bandwidth. The new density absorbs the second line's exponential weight. -/
theorem exists_single_line_K_realization {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) :
    ∃ (G : ℝ → ℂ) (g : ℝ → ℂ), AppendixBand α α Ξ G (g,g) ∧
      KquadFormBlockC N α β (g,0) = KquadFormBlockC N α β h := by
  let w := fun y : ℝ => Real.exp ((2*(β-α))*(2*Real.pi*y))
  let G := fun y : ℝ => Ψ y * (1+(w y:ℂ))
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := by dsimp [w]; fun_prop
  have hs : ContDiff ℝ (⊤ : ℕ∞) G := B.smooth.mul (contDiff_const.add (Complex.ofRealCLM.contDiff.comp hw))
  have hc : HasCompactSupport G := B.compact.mono (fun x hx he => hx (by simp [G,he]))
  have hb (y : ℝ) (hy : bandRadius Ξ < |y|) : G y = 0 := by simp [G,B.support y hy]
  let g := fun t : ℝ => holBand G (onLine α t)
  have BG : AppendixBand α α Ξ G (g,g) := ⟨hs,hc,B.nonnegXi,hb,rfl,rfl⟩
  have hm : Measurable g := (appendixBand_continuous_line1 BG).measurable
  have hi : Integrable g := holBand_integrable_line hc hs α
  have lines (x : ℝ) (hx : 0<x) : KscaleLine α g x + KscaleLine β 0 x =
      Lplus Ξ α β (appendixProfileOfDensity Ψ) x := by
    rw [← KscaleLine_sum_eq_Lplus B (by linarith) (by linarith) hab hx,B.lineα,B.lineβ]
    simp only [KscaleLine,g,Pi.zero_apply,mul_zero,zero_div,integral_zero,add_zero,
      KlineReal_holBand_eq_profile (by linarith : -1<α) hx hc hs hb,
      KlineReal_holBand_eq_profile (by linarith : -1<α) hx B.compact B.smooth B.support,
      KlineReal_holBand_eq_profile (by linarith : -1<β) hx B.compact B.smooth B.support,← mul_add]
    let S := Set.Icc (-Ξ) (min Ξ (-Real.log x))
    have int (σ : ℝ) : IntegrableOn (fun t : ℝ => Ψ (t/(2*Real.pi))*(Real.exp ((1+2*σ)*t):ℂ)) S :=
      ((B.smooth.continuous.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp
        (by fun_prop))).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_add (int α) (int β)]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    have ew : w (t/(2*Real.pi)) * Real.exp ((1+2*α)*t) = Real.exp ((1+2*β)*t) := by
      dsimp [w]
      rw [← Real.exp_add,show 2*Real.pi*(t/(2*Real.pi)) = t by field_simp]
      congr 1
      ring
    have ec := congrArg Complex.ofReal ew
    rw [Complex.ofReal_mul] at ec
    dsimp only [G]
    rw [← ec]
    ring
  let _ : etaScaleLimit.NeBot := by
    rw [etaScaleLimit,nhdsWithin_prod_eq,nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
    infer_instance
  have hlim := etaScaleContour_quadForm_tendsto_of_lines (N := N) (h := (g,0))
    hm measurable_zero hi (integrable_zero _ _ _) hα hβ hα' hβ'
  refine ⟨G,g,BG,tendsto_nhds_unique (hlim.congr' ?_) (etaScaleContour_quadForm_tendsto B hα hβ hα' hβ')⟩
  have hp : ∀ᶠ p in etaScaleLimit, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := eventually_mem_nhdsWithin
  filter_upwards [hp] with p hp
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have H := (etaScaleKernel_quadForm_eq_of_line_sum (N := N) (h := (g,0)) hα hβ hα' hβ'
    hm measurable_zero hi (integrable_zero _ _ _) lines hn hp.1 hp.2.1 hp.2.2).2
  have J := (etaScaleKernel_quadForm_eq B hα hβ hα' hβ' hab hn hp.1 hp.2.1 hp.2.2).2
  change TquadFormKernel (fun s z => etaScaleContourKernel N p.1 p.2 s z) α β (g,0) =
    TquadFormKernel (fun s z => etaScaleContourKernel N p.1 p.2 s z) α β h
  simp only [etaScaleContourKernel,neg_div,TquadFormKernel_neg]
  exact congrArg Neg.neg (H.trans J.symm)

/-- On any pair of open-Beta lines the whole residual form already has a
nonzero witness supported on its first line as soon as the cutoff is crossed. -/
theorem exists_single_line_residual_above_half {N : ℕ} [NeZero N] {α β Ξ : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hw : (N:ℝ)/2 < Real.exp Ξ) :
    ∃ v : ContourHilbert, v ∈ contourFourierBand Ξ ∧ v.ofLp.2 = 0 ∧
      inner ℂ (residualContourOperator N hα hβ hα' hβ' v) v ≠ 0 := by
  let M := ⌊(N:ℝ)/2⌋₊
  obtain ⟨R,hR,hcap⟩ := exists_between (lt_min hw (Nat.lt_floor_add_one ((N:ℝ)/2)))
  have hR₁ : 1 < R := by linarith [show (2:ℝ) ≤ N by exact_mod_cast hN]
  have hR₀ : 0 < R := zero_lt_one.trans hR₁
  let ξ := Real.log R
  have hexp : Real.exp ξ = R := Real.exp_log hR₀
  have hξ : ξ < Ξ := (Real.log_lt_iff_lt_exp hR₀).mpr (lt_min_iff.mp hcap).1
  have hγ : 0 < α/2 := by linarith
  have hγ' : α/2 < 1/2 := by linarith
  have hαγ : α ≠ α/2 := by linarith
  obtain ⟨Ψ,h,B,hK⟩ := exists_nonzero_KquadFormBlockC_above_half hN hα hγ hα' hγ' hαγ
    (show (N:ℝ)/2 < Real.exp ξ by rwa [hexp])
  obtain ⟨G,g,BG,e⟩ := exists_single_line_K_realization (N := N) B hα hγ hα' hγ' hαγ
  obtain ⟨u,hu,e₁,_⟩ := appendixBand_fourier_representation BG
  let v : ContourHilbert := WithLp.toLp 2 (u.ofLp.1,0)
  have hz (X : ℝ) : ∀ᵐ x ∂volume, bandRadius X < |x| →
      (𝓕 (0 : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) x = 0 := by
    rw [FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx using fun _ => hx
  have ha := (mem_contourFourierBand.mp hu).1
  have hv : v ∈ contourFourierBand ξ := mem_contourFourierBand.mpr ⟨ha,hz ξ⟩
  have hwide : v ∈ contourFourierBand Ξ := by
    apply mem_contourFourierBand.mpr
    refine ⟨?_,hz Ξ⟩
    have bw : bandRadius ξ ≤ bandRadius Ξ := div_le_div_of_nonneg_right hξ.le (by positivity)
    filter_upwards [ha] with x hx using fun h => hx (bw.trans_lt h)
  have hform := residual_eq_K_before_next_integer (N := N) (h := (g,0)) hα hβ hα' hβ' B.nonnegXi
    (by rw [hexp]; exact (lt_min_iff.mp hcap).2) hv e₁ (Lp.coeFn_zero ..)
  have same : KquadFormBlockC N α β (g,0) = KquadFormBlockC N α (α/2) (g,0) := by
    simp only [KquadFormBlockC,TquadFormKernel,TapplyKernel,Pi.zero_apply,mul_zero,integral_zero,add_zero]
  have eval := residualContourOperator_matrix (N := N) hα hβ hα' hβ' v v (g,0) (g,0) e₁
    (Lp.coeFn_zero ..) e₁ (Lp.coeFn_zero ..)
  exact ⟨v,hwide,rfl,fun hzero => hK ((eval.trans (hform.trans (same.trans e))).symm.trans hzero)⟩

/-- The sharp closed-band compression theorem, including repeated lines. -/
theorem residual_compression_zero_iff_half {N : ℕ} [NeZero N] {α β Ξ : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hΞ : 0 ≤ Ξ) :
    (contourFourierBand Ξ).orthogonalProjectionOnto.comp
      ((residualContourOperator N hα hβ hα' hβ').comp (contourFourierBand Ξ).subtypeL) = 0 ↔
      Real.exp Ξ ≤ (N:ℝ)/2 := by
  refine ⟨fun hz => le_of_not_gt fun hw => ?_,residual_fourierBand_compression_eq_zero hα hβ hα' hβ' hΞ⟩
  obtain ⟨v,hv,_,hn⟩ := exists_single_line_residual_above_half hN hα hβ hα' hβ' hw
  let H := contourFourierBand Ξ
  let x : H := ⟨v,hv⟩
  let T := residualContourOperator N hα hβ hα' hβ'
  have he : H.orthogonalProjectionOnto (T v) = 0 := congrArg (fun A : H →L[ℂ] H => A x) hz
  have hi := H.inner_orthogonalProjectionOnto_eq_of_mem_right x (T v)
  rw [he,inner_zero_left] at hi
  exact hn hi.symm

end BandCollapse
