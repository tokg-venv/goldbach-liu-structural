import KAppendixOriginProfile
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The unconditional C¹ endpoint in Appendix K3 -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace BandCollapse

/-- The overlap has a continuous first derivative on the closed half-line:
the ratio sqrt(x)/(2 sqrt(x+A)) is uniformly bounded by one half for A≥0. -/
theorem originRootOverlap_contDiffOn_one {δ : ℝ} (hd : 0 < δ) :
    ContDiffOn ℝ 1 (originRootOverlap δ) (Ici 0) := by
  let μ := volume.restrict (Ioc 0 δ)
  have mem : ∀ᵐ x ∂μ, x ∈ Ioc 0 δ := ae_restrict_mem measurableSet_Ioc
  have ci (c : ℝ) : Integrable (fun _ : ℝ => c) μ := by
    exact integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne
  let F (A x : ℝ) := Real.sqrt x*Real.sqrt (x+A)
  let D (A x : ℝ) := Real.sqrt x/(2*Real.sqrt (x+A))
  let G (A : ℝ) := ∫ x, D A x ∂μ
  have repr : originRootOverlap δ = fun A => ∫ x, F A x ∂μ := by
    funext A
    exact intervalIntegral.integral_of_le hd.le
  have fm (A : ℝ) : Continuous (F A) := by dsimp [F]; fun_prop
  have dim (A : ℝ) : AEStronglyMeasurable (D A) μ := by
    apply Measurable.aestronglyMeasurable; dsimp [D]; fun_prop
  have bd {A x : ℝ} (ha : 0≤A) (hx : 0<x) : ‖D A x‖ ≤ 1/2 := by
    have pos : 0<Real.sqrt (x+A) := Real.sqrt_pos.mpr (by linarith)
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [D]; positivity : 0≤D A x)]
    dsimp [D]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [Real.sqrt_le_sqrt (show x≤x+A by linarith)]
  have dc : ContinuousOn G (Ici 0) := by
    refine continuousOn_of_dominated (fun a _ => dim a) ?_ (ci (1/2)) ?_
    · intro A ha
      filter_upwards [mem] with x hx using bd ha hx.1
    · filter_upwards [mem] with x hx
      intro a ha
      refine continuousWithinAt_const.div ?_ ?_
      · exact continuousWithinAt_const.mul ((Real.continuous_sqrt.comp ((continuous_const (y:=x)).add continuous_id)).continuousWithinAt)
      · exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hx.1 ha)).ne'
  have der {A : ℝ} (ha : 0<A) : HasDerivAt (originRootOverlap δ) (G A) A := by
    rw [repr]
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds ha)
      (Eventually.of_forall fun a => (fm a).aestronglyMeasurable)
      ((fm A).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (dim A) (bound:=fun _ => (1/2:ℝ)) _ (ci (1/2)) _).2
    · filter_upwards [mem] with x hx
      exact fun a hap => bd (le_of_lt hap) hx.1
    · filter_upwards [mem] with x hx
      intro a hap
      have hp : 0<x+a := add_pos hx.1 hap
      have hh := (Real.hasDerivAt_sqrt hp.ne').comp a ((hasDerivAt_id a).const_add x)
      simpa [D,F,Function.comp_def,div_eq_mul_inv] using hh.const_mul (Real.sqrt x)
  have near : ContinuousAt (originRootOverlap δ) 0 := by
    rw [repr]
    apply continuousAt_of_dominated (Eventually.of_forall fun a => (fm a).aestronglyMeasurable)
      _ (ci (Real.sqrt δ*Real.sqrt (δ+1))) _
    · filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with A ha
      filter_upwards [mem] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity : 0≤F A x)]
      exact mul_le_mul (Real.sqrt_le_sqrt hx.2)
        (Real.sqrt_le_sqrt (add_le_add hx.2 (le_of_lt ha))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact Eventually.of_forall fun x => (show Continuous (fun A => F A x) by dsimp [F]; fun_prop).continuousAt
  have hd0 : HasDerivWithinAt (originRootOverlap δ) (G 0) (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0)
      (fun a ha => (der ha).differentiableAt.differentiableWithinAt) near.continuousWithinAt self_mem_nhdsWithin
    apply ((dc 0 (by simp : (0:ℝ) ∈ Ici 0)).mono Ioi_subset_Ici_self).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha using (der ha).deriv.symm
  have allD {a : ℝ} (ha : 0≤a) : HasDerivWithinAt (originRootOverlap δ) (G a) (Ici 0) a := by
    rcases ha.eq_or_lt with h|h
    · subst a; exact hd0
    · exact (der h).hasDerivWithinAt
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  exact ⟨fun a ha => (allD ha).differentiableWithinAt,
    dc.congr (fun a ha => (allD ha).derivWithin (uniqueDiffOn_Ici 0 a ha))⟩


/-- Every smooth band profile gives a C¹ scale function up to zero.
No vanishing-moment condition is needed at this order. -/
theorem Fh_contDiffOn_one_Ici {Ξ α β : ℝ} {f : ℝ → ℂ} (hΞ : 0≤Ξ) (hf : AppendixProfile Ξ f) :
    ContDiffOn ℝ 1 (Fh Ξ α β f) (Ici 0) := by
  let a := Real.exp (-Ξ)
  let δ := a/4
  have hd : 0<δ := by dsimp [δ,a]; positivity
  let C := originAmplitudeMoment Ξ α β f
  have germ (x : ℝ) (hx : x<a) : weightedLplus Ξ α β f x = C*(Real.sqrt x:ℂ) :=
    weightedLplus_eq_origin_moment f hΞ hx
  obtain ⟨T,smooth,tail⟩ := I1_eq_originPart_add_smooth (α:=α) (β:=β) hΞ hf hd
  let m := Complex.normSq C * ∫ t : ℝ in 0..1, Real.sqrt t*Real.sqrt (1-t)
  let Q (A : ℝ) := 2*(Complex.normSq C*originRootOverlap δ A+T A)-m*A^2
  have cQ : ContDiffOn ℝ 1 Q (Ici 0) :=
    (contDiffOn_const.mul ((contDiffOn_const.mul (originRootOverlap_contDiffOn_one hd)).add
      (smooth.of_le (by norm_num)).contDiffOn)).sub
      (show ContDiff ℝ 1 (fun x : ℝ => m*x^2) by fun_prop).contDiffOn
  intro x hx
  rcases (show 0≤x from hx).eq_or_lt with he|hp
  · subst x
    apply (cQ 0 (by simp)).congr_of_eventuallyEq_of_mem _ (by simp : (0:ℝ) ∈ Ici 0)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with A hA hAs
    have ha : 0≤A := hA
    have hs : A<δ := hAs
    have cut : δ+A<a := by dsimp [δ] at *; linarith
    have i3 := I3_eq_origin_quadratic ha (by linarith : A<a) germ
    rw [Fh,tail A ha,originI1Part_eq_root hd.le ha cut germ,i3]
  · exact (((contDiffOn_Fh hΞ hf).of_le (by norm_num)).contDiffAt (Ioi_mem_nhds hp)).contDiffWithinAt

end BandCollapse
