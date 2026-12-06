/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixQuadraticContinuity
import KAppendixSharpness

/-! # The bounded map from an angular L² band profile to the contour lines -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped FourierTransform Topology
namespace BandCollapse

private abbrev LineSpace := Lp ℂ 2 (volume : Measure ℝ)

private theorem dilate_memLp {c : ℝ} (hc : c ≠ 0) (f : LineSpace) :
    MemLp (fun x : ℝ => f (c*x)) 2 := by
  apply (memLp_two_iff_integrable_sq_norm ((Lp.memLp f).aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc))).2
  exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)).comp_mul_left' hc

private def dilate {c : ℝ} (hc : c ≠ 0) (f : LineSpace) : LineSpace := (dilate_memLp hc f).toLp _

private theorem dilate_ae {c : ℝ} (hc : c ≠ 0) (f : LineSpace) :
    ⇑(dilate hc f) =ᵐ[volume] fun x => f (c*x) := (dilate_memLp hc f).coeFn_toLp

private def dilateCLM {c : ℝ} (hc : c ≠ 0) : LineSpace →L[ℂ] LineSpace := by
  have hm := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).tendsto_ae
  refine LinearMap.mkContinuous (LinearMap.mk (AddHom.mk (dilate hc) ?_) ?_) (Real.sqrt |c⁻¹|) ?_
  · intro f g; apply Lp.ext
    filter_upwards [dilate_ae hc (f+g), Lp.coeFn_add (dilate hc f) (dilate hc g), hm.eventually (Lp.coeFn_add f g),
      dilate_ae hc f, dilate_ae hc g] with x h h' h1 h2 h3
    change (f+g) (c*x) = f (c*x)+g (c*x) at h1
    simp only [Pi.add_apply] at h'
    rw [h,h',h1,h2,h3]
  · intro a f; apply Lp.ext
    filter_upwards [dilate_ae hc (a • f), Lp.coeFn_smul a (dilate hc f),
      hm.eventually (Lp.coeFn_smul a f), dilate_ae hc f] with x h h' h1 h2
    change (a • f) (c*x) = a • f (c*x) at h1
    simp only [Pi.smul_apply] at h'
    simp only [RingHom.id_apply]
    rw [h,h',h1,h2]
  · intro f
    change ‖dilate hc f‖ ≤ Real.sqrt |c⁻¹| * ‖f‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), norm_Lp_two_sq_eq_integral, norm_Lp_two_sq_eq_integral f]
    apply le_of_eq
    calc
      _ = ∫ x : ℝ, ‖f (c*x)‖^2 := integral_congr_ae (by filter_upwards [dilate_ae hc f] with x hx; rw [hx])
      _ = _ := Measure.integral_comp_mul_left (fun y => ‖f y‖^2) c

private def spectralWeight (Ξ σ t : ℝ) : ℂ :=
  (Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)).indicator
    (fun ξ : ℝ => (Real.sqrt (2*Real.pi) : ℂ) * Complex.exp (2*Real.pi*(ξ:ℂ)*(σ:ℂ))) t

private theorem spectralWeight_memLp (Ξ σ : ℝ) : MemLp (spectralWeight Ξ σ) ⊤ := by
  let S := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)
  let G := fun ξ : ℝ => (Real.sqrt (2*Real.pi) : ℂ) * Complex.exp (2*Real.pi*(ξ:ℂ)*(σ:ℂ))
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (show ContinuousOn (fun ξ => ‖G ξ‖) S from hc.norm.continuousOn)
  apply memLp_top_of_bound (hc.measurable.indicator measurableSet_Icc).aestronglyMeasurable (max C 0)
  filter_upwards with t
  by_cases h : t ∈ S
  · rw [Set.indicator_of_mem h]; exact (hC ⟨t,h,rfl⟩).trans (le_max_left _ _)
  · change ‖S.indicator G t‖ ≤ _
    rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _

private def bandWeightCLM (Ξ σ : ℝ) : LineSpace →L[ℂ] LineSpace :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 ((spectralWeight_memLp Ξ σ).toLp _)

private theorem bandWeightCLM_ae (Ξ σ : ℝ) (f : LineSpace) :
    ⇑(bandWeightCLM Ξ σ f) =ᵐ[volume] fun t => spectralWeight Ξ σ t * f t := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) ((spectralWeight_memLp Ξ σ).toLp _) f,
    (spectralWeight_memLp Ξ σ).coeFn_toLp] with x h hx
  exact h.trans (by rw [hx]; rfl)

private theorem two_pi_ne_zero : 2*Real.pi ≠ 0 := by positivity

/-- Extend the angular Fourier profile to one vertical line as a bounded linear
map on L². The weight is clipped to the specified band before transformation. -/
def bandLineL2 (Ξ σ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (dilateCLM (by norm_num : (-1:ℝ) ≠ 0)).comp
    ((Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((bandWeightCLM Ξ σ).comp (dilateCLM two_pi_ne_zero)))

/-- The L² line map agrees with holBand for every representative supported
almost everywhere in the angular band. -/
theorem bandLineL2_ae {Ξ σ : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)) {φ : ℝ → ℂ}
    (hφ : ⇑f =ᵐ[volume] φ) (hs : ∀ᵐ x ∂volume, Ξ < |x| → φ x = 0) :
    ⇑(bandLineL2 Ξ σ f) =ᵐ[volume] fun t => holBand (appendixDensity φ) (onLine σ t) := by
  let F := bandWeightCLM Ξ σ (dilateCLM two_pi_ne_zero f)
  let D := holBandDensity (appendixDensity φ) σ
  let S := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)
  have hm := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_pi_ne_zero).tendsto_ae
  have he : ⇑F =ᵐ[volume] D := by
    filter_upwards [bandWeightCLM_ae Ξ σ (dilateCLM two_pi_ne_zero f), dilate_ae two_pi_ne_zero f,
      hm.eventually hφ,hm.eventually hs] with t h h1 h2 h3
    change f (2*Real.pi*t) = φ (2*Real.pi*t) at h2
    change Ξ < |2*Real.pi*t| → φ (2*Real.pi*t) = 0 at h3
    rw [show F t = spectralWeight Ξ σ t * dilate two_pi_ne_zero f t from h, h1,h2]
    by_cases ht : t ∈ S
    · dsimp only [spectralWeight,D,holBandDensity,appendixDensity]
      rw [Set.indicator_of_mem ht]; ring
    · have hx : bandRadius Ξ < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
      have hh : Ξ < |2*Real.pi*t| := by
        rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi),mul_comm]
        exact (div_lt_iff₀ (by positivity : 0<2*Real.pi)).1 hx
      simp [spectralWeight,D,holBandDensity,appendixDensity,h3 hh]
  have hInt : Integrable (⇑F) := by
    have hc := ((Lp.memLp F).locallyIntegrable (by norm_num)).integrableOn_isCompact (k := S) isCompact_Icc
    apply (hc.integrable_indicator measurableSet_Icc).congr
    filter_upwards [bandWeightCLM_ae Ξ σ (dilateCLM two_pi_ne_zero f)] with t ht
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,show F t = _ from ht]
      unfold spectralWeight
      rw [Set.indicator_of_notMem h,zero_mul]
  have hF : 𝓕 (⇑F) =ᵐ[volume] ⇑(𝓕 F : LineSpace) := by
    simpa using fourierIntegral_ae_eq_Lp hInt (Lp.memLp F)
  have hneg := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (by norm_num : (-1:ℝ) ≠ 0)).tendsto_ae
  filter_upwards [dilate_ae (by norm_num : (-1:ℝ) ≠ 0) (𝓕 F : LineSpace),hneg.eventually hF] with t ht hFourier
  change (dilate (by norm_num : (-1:ℝ) ≠ 0) (𝓕 F : LineSpace)) t = _
  rw [ht]
  change 𝓕 (⇑F) (-1*t) = (𝓕 F : LineSpace) (-1*t) at hFourier
  rw [← hFourier,neg_one_mul,onLine,holBand_line_eq_fourierInv,Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae he _

end BandCollapse
