import KAppendixOrigin
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # The remainder at the lower endpoint in Appendix K3 -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace BandCollapse

/-- On x≥δ the shifted factor in the autocorrelation can be replaced by
a globally smooth compactly supported function for every nonnegative A. -/
theorem originTail_smooth {g : ℝ → ℂ} (hg : ScaleAmplitude g) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) T ∧ ∀ A : ℝ, 0 ≤ A →
      T A = (∫ x in Ioi δ, starRingEnd ℂ (g x) * g (x+A)).re := by
  classical
  obtain ⟨k,hk,_,eq,supp⟩ := (continuous_scaleAmplitude hg).exists_contDiff_approx_and_eqOn (⊤ : ℕ∞)
    (continuous_const (y:=(1:ℝ))) (fun _ => zero_lt_one) (isClosed_Ici (a:=δ))
    (isOpen_Ioi.mem_nhdsSet.mpr (show Ici δ ⊆ Ioi 0 from fun _ hx => hd.trans_le hx))
    hg.smooth
  have ks : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_scaleAmplitude hg) (supp.trans subset_closure)
  let w := (Ioi δ).indicator (fun x : ℝ => starRingEnd ℂ (g x))
  have gi := (continuous_scaleAmplitude hg).integrable_of_hasCompactSupport (μ:=volume)
    (hasCompactSupport_scaleAmplitude hg)
  have wi : Integrable w := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp gi).indicator measurableSet_Ioi
  let H := (fun x : ℝ => w (-x)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] k
  have smooth : ContDiff ℝ (⊤ : ℕ∞) H :=
    ks.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) wi.comp_neg.locallyIntegrable hk
  refine ⟨fun A => (H A).re,Complex.reCLM.contDiff.comp smooth,fun A ha => ?_⟩
  apply congrArg Complex.re
  have flip : H A = ∫ x, w x * k (x+A) := by
    unfold H
    rw [convolution_def]
    simpa [sub_eq_add_neg,add_comm] using (integral_neg_eq_self (fun x : ℝ => w x*k (x+A)) volume)
  rw [flip,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : δ<x
  · simp [w,hx,eq (show x+A ∈ Ici δ from by change δ≤_; linarith)]
  · simp [w,hx]

/-- On the right of zero, the actual I1 of the paper is the singular
bottom piece plus the restriction of one globally smooth function. -/
theorem I1_eq_originPart_add_smooth {Ξ α β : ℝ} {f : ℝ → ℂ} (hΞ : 0 ≤ Ξ)
    (hf : AppendixProfile Ξ f) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) T ∧ ∀ A : ℝ, 0 ≤ A →
      (I1 Ξ α β f A).re = originI1Part (weightedLplus Ξ α β f) δ A + T A := by
  let g := weightedLplus Ξ α β f
  have hg : ScaleAmplitude g := scaleAmplitude_weightedLplus hΞ hf
  obtain ⟨T,smooth,eq⟩ := originTail_smooth hg hd
  refine ⟨T,smooth,fun A ha => ?_⟩
  let F (x : ℝ) := starRingEnd ℂ (g x)*g (x+A)
  have G := continuous_scaleAmplitude hg
  have cF : Continuous F := (Complex.continuous_conj.comp G).mul (G.comp (continuous_id.add continuous_const))
  have supp : HasCompactSupport (fun x => starRingEnd ℂ (g x)) :=
    (hasCompactSupport_scaleAmplitude hg).comp_left (map_zero _)
  have Fi : Integrable F := cF.integrable_of_hasCompactSupport supp.mul_right
  have full : (∫ x, F x) = ∫ x in Ioi 0, F x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [F,hg.nonpos _ (le_of_not_gt hx)]
  rw [I1_eq_integral_weightedLplus ha,eq A ha]
  change (∫ x, F x).re = _ + (∫ x in Ioi δ, F x).re
  rw [full, ←intervalIntegral.integral_interval_add_Ioi (b:=δ) Fi.integrableOn Fi.integrableOn,Complex.add_re]
  congr 1
  exact (Complex.reCLM.intervalIntegral_comp_comm (cF.intervalIntegrable 0 δ)).symm


/-- The reflected product is exactly quadratic below the germ cutoff. -/
theorem I3_eq_origin_quadratic {Ξ α β A a : ℝ} {f : ℝ → ℂ} {C : ℂ}
    (ha : 0≤A) (cutoff : A<a)
    (germ : ∀ x<a, weightedLplus Ξ α β f x=C*(Real.sqrt x:ℂ)) :
    (I3 Ξ α β f A).re =
      (Complex.normSq C*(∫ t : ℝ in 0..1, Real.sqrt t * Real.sqrt (1-t)))*A^2 := by
  let g := weightedLplus Ξ α β f
  let F (x : ℝ) := starRingEnd ℂ (g x)*g (A-x)
  have loc : (∫ x, F x) = ∫ x in 0..A, F x := by
    rw [intervalIntegral.integral_of_le ha]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases h : x≤0
    · simp [F,g,weightedLplus_eq_zero_of_nonpos h]
    · have hx' : A<x := lt_of_not_ge (fun hx' => hx ⟨lt_of_not_ge h,hx'⟩)
      simp [F,g,weightedLplus_eq_zero_of_nonpos (sub_nonpos.mpr hx'.le)]
  have point : (∫ x in 0..A, F x) =
      (Complex.normSq C:ℂ) * ((∫ x in 0..A, Real.sqrt x*Real.sqrt (A-x):ℝ):ℂ) := by
    rw [← intervalIntegral.integral_ofReal,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    dsimp [F,g]
    rw [germ x (hx.2.trans_lt cutoff),germ (A-x) (by linarith [hx.1])]
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  have scale := intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=1) (fun x : ℝ => Real.sqrt x*Real.sqrt (A-x)) A
  simp only [smul_eq_mul,mul_zero,mul_one] at scale
  have sq : (∫ x in 0..A, Real.sqrt x*Real.sqrt (A-x)) =
      A^2*(∫ t : ℝ in 0..1, Real.sqrt t*Real.sqrt (1-t)) := by
    rw [← scale]
    have eq (t : ℝ) : Real.sqrt (A*t)*Real.sqrt (A-A*t)=A*(Real.sqrt t*Real.sqrt (1-t)) := by
      rw [show A-A*t=A*(1-t) by ring,Real.sqrt_mul ha,Real.sqrt_mul ha]
      nlinarith only [congrArg (· * (Real.sqrt t*Real.sqrt (1-t))) (Real.sq_sqrt ha)]
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [I3_eq_integral_weightedLplus]
  change (∫ x, F x).re = _
  rw [loc,point,sq,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- A nonzero square-root germ prevents the paper's Fh from being C²
on any right neighborhood of zero, including on the closed half-line. -/
theorem Fh_not_contDiffOn_at_origin_of_nonzero_germ {Ξ α β a : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (ha : 0<a) {C : ℂ} (hC : C≠0)
    (germ : ∀ x<a, weightedLplus Ξ α β f x=C*(Real.sqrt x:ℂ)) {r : ℝ} (hr : 0<r) :
    ¬ ContDiffOn ℝ 2 (Fh Ξ α β f) (Icc 0 r) := by
  intro sm
  let δ := a/4
  let b := min δ r
  have hd : 0<δ := by dsimp [δ]; positivity
  have hb : 0<b := lt_min hd hr
  have bδ : b≤δ := min_le_left _ _
  have cut : δ+b<a := by dsimp [δ] at *; linarith
  obtain ⟨T,hT,tail⟩ := I1_eq_originPart_add_smooth (α:=α) (β:=β) hΞ hf hd
  let m := Complex.normSq C*(∫ t : ℝ in 0..1, Real.sqrt t*Real.sqrt (1-t))
  have poly : ContDiff ℝ 2 (fun x : ℝ => m*x^2) := by fun_prop
  have restricted := sm.mono (Icc_subset_Icc_right (show b≤r from min_le_right _ _))
  apply not_contDiffOn_originI1Part hd hb cut hC germ
  have regular : ContDiffOn ℝ 2 (fun x => (Fh Ξ α β f x+m*x^2)/2-T x) (Icc 0 b) :=
    ((restricted.add poly.contDiffOn).div_const 2).sub (hT.of_le (by norm_num)).contDiffOn
  apply regular.congr
  intro A hA
  have i1 := tail A hA.1
  have i3 := I3_eq_origin_quadratic hA.1 (lt_of_le_of_lt hA.2 (by linarith : b<a)) germ
  dsimp only [Fh]
  change (I3 Ξ α β f A).re = m*A^2 at i3
  linarith only [i1,i3]

end BandCollapse
