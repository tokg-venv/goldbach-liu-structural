import KAppendixOriginRemainder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A band profile disproving the original K3 endpoint claim -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Topology Convolution
namespace BandCollapse

/-- For every positive bandwidth, the same smooth band profile works for
all pairs of vertical lines. Its scale function fails to be C² on every
right interval of positive length, including in the open Beta regime. -/
theorem exists_Fh_not_contDiffOn_two_origin {Ξ : ℝ} (hΞ : 0<Ξ) :
    ∃ f : ℝ → ℂ, AppendixProfile Ξ f ∧ ∀ α β : ℝ, ∀ r : ℝ, 0<r →
      ¬ ContDiffOn ℝ 2 (Fh Ξ α β f) (Icc 0 r) := by
  obtain ⟨w,hs,hc,hd,rangeW,hw⟩ := exists_contDiff_tsupport_subset (n:=(⊤ : ℕ∞))
    (Ioo_mem_nhds (neg_lt_zero.mpr hΞ) hΞ : Ioo (-Ξ) Ξ ∈ 𝓝 0)
  let f := fun x : ℝ => (w x:ℂ)
  have nonneg (x : ℝ) : 0≤w x := (rangeW ⟨x,rfl⟩).1
  have profile : AppendixProfile Ξ f := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hd,hc.comp_left (by simp : ((0:ℝ):ℂ)=0),fun x hx => ?_⟩
    have zero : w x=0 := by
      by_contra hn
      have mem := hs (subset_tsupport w (Function.mem_support.mpr hn))
      exact (not_le.mpr hx) (abs_le.mpr ⟨mem.1.le,mem.2.le⟩)
    simp [f,zero]
  refine ⟨f,profile,fun α β r hr => ?_⟩
  let M (σ : ℝ) := ∫ x in (-Ξ)..Ξ, w x*Real.exp ((1+2*σ)*x)
  have pos (σ : ℝ) : 0 < M σ := by
    apply intervalIntegral.integral_pos (by linarith) (hd.continuous.mul (by fun_prop)).continuousOn
    · intro x _
      exact mul_nonneg (nonneg x) (Real.exp_pos _).le
    · refine ⟨0,⟨by linarith, hΞ.le⟩,?_⟩
      simp [hw]
  let C : ℝ := Real.sqrt (2*Real.pi)*∑ σ ∈ ({α,β}:Finset ℝ), M σ
  have cp : 0<C := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Finset.sum_pos' (fun i _ => (pos i).le) ⟨α, by simp, pos α⟩)
  apply Fh_not_contDiffOn_at_origin_of_nonzero_germ hΞ.le profile (Real.exp_pos (-Ξ))
    (Complex.ofReal_ne_zero.mpr cp.ne') _ hr
  intro x hx
  unfold weightedLplus
  rw [max_eq_right hx.le,Real.log_exp,neg_neg,max_eq_right (by linarith : -Ξ≤Ξ)]
  simp only [f,← Complex.ofReal_mul,intervalIntegral.integral_ofReal,←Complex.ofReal_sum]
  dsimp only [C,M]
  push_cast
  ring


/-- The coefficient of sqrt(x) in the actual weighted line amplitude
below exp(-Ξ). It depends on the profile and the two vertical lines. -/
def originAmplitudeMoment (Ξ α β : ℝ) (f : ℝ → ℂ) : ℂ :=
  (Real.sqrt (2*Real.pi) : ℂ) * ∑ σ ∈ ({α,β}:Finset ℝ),
    ∫ ξ in (-Ξ)..Ξ, f ξ * (Real.exp ((1+2*σ)*ξ):ℂ)

theorem weightedLplus_eq_origin_moment {Ξ α β x : ℝ} (f : ℝ → ℂ) (hΞ : 0≤Ξ)
    (hx : x<Real.exp (-Ξ)) :
    weightedLplus Ξ α β f x=originAmplitudeMoment Ξ α β f * (Real.sqrt x:ℂ) := by
  unfold weightedLplus originAmplitudeMoment
  rw [max_eq_right hx.le,Real.log_exp,neg_neg,max_eq_right (by linarith : -Ξ≤Ξ)]
  ring

/-- Vanishing of the moment removes the amplitude's square-root germ.
Both resulting convolutions are smooth up to the origin. -/
theorem Fh_contDiffOn_Ici_of_originMoment_zero {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (hm : originAmplitudeMoment Ξ α β f=0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Fh Ξ α β f) (Ici 0) := by
  let g := weightedLplus Ξ α β f
  have hg : ScaleAmplitude g := scaleAmplitude_weightedLplus hΞ hf
  have global : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < Real.exp (-Ξ)
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [show g y = _ from weightedLplus_eq_origin_moment (α:=α) (β:=β) f hΞ hy, hm, zero_mul]
    · exact hg.smooth.contDiffAt (Ioi_mem_nhds ((Real.exp_pos _).trans_le (le_of_not_gt hx)))
  have supp := hasCompactSupport_scaleAmplitude hg
  let w (x : ℝ) := starRingEnd ℂ (g x)
  have wi : Integrable w := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
    ((continuous_scaleAmplitude hg).integrable_of_hasCompactSupport (μ:=volume) supp)
  let H := (fun x : ℝ => w (-x)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g
  let J := w ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g
  have cH : ContDiff ℝ (⊤ : ℕ∞) H := supp.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) wi.comp_neg.locallyIntegrable global
  have cJ : ContDiff ℝ (⊤ : ℕ∞) J := supp.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) wi.locallyIntegrable global
  have cQ : ContDiff ℝ (⊤ : ℕ∞) (fun A => 2*(H A).re-(J A).re) :=
    (contDiff_const.mul (Complex.reCLM.contDiff.comp cH)).sub (Complex.reCLM.contDiff.comp cJ)
  apply cQ.contDiffOn.congr
  intro A ha
  have quad : I1 Ξ α β f A=H A := by
    rw [I1_eq_integral_weightedLplus ha]
    unfold H
    rw [convolution_def]
    simpa [g,w,sub_eq_add_neg,add_comm] using
      (integral_neg_eq_self (fun x : ℝ => starRingEnd ℂ (g x)*g (x+A)) volume).symm
  have reflected : I3 Ξ α β f A=J A := by rw [I3_eq_integral_weightedLplus]; rfl
  simp only [Fh,quad,reflected]

/-- Exact endpoint criterion for K3: the requested smoothness on the
closed half-line holds precisely when this explicit weighted moment vanishes. -/
theorem Fh_contDiffOn_Ici_iff_originMoment_zero {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Fh Ξ α β f) (Ici 0) ↔ originAmplitudeMoment Ξ α β f=0 := by
  refine ⟨fun smooth => ?_,Fh_contDiffOn_Ici_of_originMoment_zero hΞ hf⟩
  by_contra hm
  exact Fh_not_contDiffOn_at_origin_of_nonzero_germ hΞ hf (Real.exp_pos (-Ξ)) hm
    (fun _ hx => weightedLplus_eq_origin_moment f hΞ hx) (r:=1) zero_lt_one
    ((smooth.of_le (by norm_num)).mono Icc_subset_Ici_self)

end BandCollapse
