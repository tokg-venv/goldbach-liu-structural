/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixVanishing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Sharpness of the half-bandwidth threshold on smooth contour inputs -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology
namespace BandCollapse

/-- Convert an angular-frequency profile to the Fourier convention of holBand. -/
def appendixDensity (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi) : ℂ) * f (2*Real.pi*t)

/-- The contour restrictions associated to one angular-frequency profile. -/
def appendixContour (α β : ℝ) (f : ℝ → ℂ) : ContourFun :=
  (fun t => holBand (appendixDensity f) (onLine α t),
   fun t => holBand (appendixDensity f) (onLine β t))

theorem appendixProfileOfDensity_appendixDensity (f : ℝ → ℂ) :
    appendixProfileOfDensity (appendixDensity f) = f := by
  funext t
  unfold appendixProfileOfDensity appendixDensity
  rw [show 2*Real.pi*(t/(2*Real.pi)) = t by field_simp]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

theorem appendixBand_of_angularProfile {Ξ : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (α β : ℝ) :
    AppendixBand α β Ξ (appendixDensity f) (appendixContour α β f) := by
  have hπ : 0 < 2*Real.pi := by positivity
  have hz (t : ℝ) (ht : bandRadius Ξ < |t|) : appendixDensity f t = 0 := by
    have he : Ξ < |2*Real.pi*t| := by
      rw [abs_mul, abs_of_pos hπ, mul_comm]
      exact (div_lt_iff₀ hπ).mp ht
    simp [appendixDensity, hf.support _ he]
  refine ⟨contDiff_const.mul (hf.smooth.comp (contDiff_const.mul contDiff_id)), ?_, hΞ, hz, rfl, rfl⟩
  exact HasCompactSupport.intro (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
    isCompact_Icc (fun t ht => hz t (lt_of_not_ge fun h => ht (abs_le.mp h)))

private def realScaleAmplitude (Ξ α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (2*Real.pi) * Real.sqrt x * ∑ σ ∈ ({α, β} : Finset ℝ),
    ∫ ξ in (-Ξ)..(max (-Ξ) (-Real.log (max x (Real.exp (-Ξ))))),
      f ξ * Real.exp ((1+2*σ)*ξ)

private theorem weightedLplus_real_eq (Ξ α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    weightedLplus Ξ α β (fun ξ => (f ξ : ℂ)) x = (realScaleAmplitude Ξ α β f x : ℂ) := by
  simp only [weightedLplus, realScaleAmplitude, Complex.ofReal_mul, Complex.ofReal_sum,
    ← intervalIntegral.integral_ofReal, Complex.ofReal_mul]

private theorem realScaleAmplitude_nonneg {f : ℝ → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (Ξ α β x : ℝ) :
    0 ≤ realScaleAmplitude Ξ α β f x := by
  unfold realScaleAmplitude
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun σ _ => intervalIntegral.integral_nonneg (le_max_left _ _)
    fun ξ _ => mul_nonneg (hf ξ) (Real.exp_pos _).le

private theorem realScaleAmplitude_pos {f : ℝ → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (hc : Continuous f)
    {Ξ α β x y : ℝ} (hΞ : 0 ≤ Ξ) (hx : 1 ≤ x)
    (hy : y ∈ Set.Ioo (-Ξ) (-Real.log x)) (hfy : 0 < f y) :
    0 < realScaleAmplitude Ξ α β f x := by
  have hx' := zero_lt_one.trans_le hx
  have he : Real.exp (-Ξ) ≤ x := (Real.exp_le_one_iff.mpr (by linarith)).trans hx
  simp only [realScaleAmplitude, max_eq_left he, max_eq_right (hy.1.trans hy.2).le]
  apply mul_pos (by positivity)
  refine Finset.sum_pos' (fun σ _ => intervalIntegral.integral_nonneg (hy.1.trans hy.2).le
    (fun ξ _ => mul_nonneg (hf ξ) (Real.exp_pos _).le)) ?_
  refine ⟨α, by simp, ?_⟩
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) (g := fun ξ => f ξ * Real.exp ((1+2*α)*ξ)) (hy.1.trans hy.2)
    continuousOn_const (hc.mul (by fun_prop)).continuousOn
    (fun ξ _ => mul_nonneg (hf ξ) (Real.exp_pos _).le) ⟨y, ⟨hy.1.le,hy.2.le⟩, mul_pos hfy (Real.exp_pos _)⟩
  simpa using h

/-- A nonnegative smooth profile with positive mass below the midpoint cutoff
has strictly negative scale value once the translate is outside support. -/
theorem Fh_neg_of_positive_profile {Ξ α β A y : ℝ} {f : ℝ → ℝ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ (fun ξ => (f ξ : ℂ))) (hc : Continuous f)
    (hpos : ∀ ξ, 0 ≤ f ξ) (hA : Real.exp Ξ ≤ A) (hhalf : 1 ≤ A/2)
    (hy : y ∈ Set.Ioo (-Ξ) (-Real.log (A/2))) (hfy : 0 < f y) :
    Fh Ξ α β (fun ξ => (f ξ : ℂ)) A < 0 := by
  let g := realScaleAmplitude Ξ α β f
  have hfun : g = fun x => (weightedLplus Ξ α β (fun ξ => (f ξ : ℂ)) x).re := by
    funext x; rw [weightedLplus_real_eq, Complex.ofReal_re]
  have hg : Continuous g := by rw [hfun]; exact Complex.continuous_re.comp (continuous_weightedLplus hf)
  have hgs : HasCompactSupport g := by
    rw [hfun]
    exact (weightedLplus_hasCompactSupport hΞ).comp_left (by simp : (0:ℂ).re = 0)
  have hj : Continuous (fun x => g x * g (A-x)) := hg.mul (hg.comp (continuous_const.sub continuous_id))
  have hgp : 0 < g (A/2) := realScaleAmplitude_pos hpos hc hΞ hhalf hy hfy
  have hI : 0 < ∫ x : ℝ, g x * g (A-x) := by
    apply integral_pos_of_integrable_nonneg_nonzero hj (hj.integrable_of_hasCompactSupport hgs.mul_right)
      (fun x => mul_nonneg (realScaleAmplitude_nonneg hpos _ _ _ _) (realScaleAmplitude_nonneg hpos _ _ _ _))
      (x := A/2)
    simpa only [show A-A/2 = A/2 by ring] using (mul_pos hgp hgp).ne'
  rw [Fh, I1_eq_zero_of_exp_le hΞ hA, Complex.zero_re, mul_zero, zero_sub, neg_lt_zero,
    I3_eq_integral_weightedLplus]
  simp only [weightedLplus_real_eq, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_re]
  exact hI

/-- Sharpness of the half-bandwidth threshold. For every wider band a smooth
Fourier density gives a strictly nonzero continued K quadratic form. -/
theorem exists_nonzero_KquadFormBlockC_above_half {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (hab : α ≠ β) (hwide : (N : ℝ)/2 < Real.exp Ξ) :
    ∃ (Ψ : ℝ → ℂ) (h : ContourFun), AppendixBand α β Ξ Ψ h ∧ KquadFormBlockC N α β h ≠ 0 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hhalf : 1 ≤ (N:ℝ)/2 := by linarith
  obtain ⟨R, hR, hR'⟩ := exists_between (lt_min hwide (by linarith : (N:ℝ)/2 < N))
  have hRN := (lt_min_iff.mp hR').2
  have hRE := (lt_min_iff.mp hR').1
  let ξ := Real.log R
  have hR1 := hhalf.trans_lt hR
  have hR0 := zero_lt_one.trans hR1
  have hexp : Real.exp ξ = R := Real.exp_log hR0
  have hξ : 0 < ξ := Real.log_pos hR1
  have hξΞ : ξ < Ξ := (Real.log_lt_iff_lt_exp hR0).mpr hRE
  have hl : -ξ < -Real.log ((N:ℝ)/2) := neg_lt_neg ((Real.log_lt_log (by linarith) hR))
  obtain ⟨y, hy, hy'⟩ := exists_between hl
  let S := Set.Ioo (-ξ) (-Real.log ((N:ℝ)/2))
  obtain ⟨f, hs, _, hd, hr, hfy⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ioo_mem_nhds hy hy' : S ∈ 𝓝 y)
  have hlog : 0 ≤ Real.log ((N:ℝ)/2) := Real.log_nonneg hhalf
  have hf0 (x : ℝ) (hx : ξ < |x|) : f x = 0 := by
    by_contra hne
    have hx' : x ∈ S := hs (subset_tsupport f (Function.mem_support.mpr hne))
    exact (not_le.mpr hx) (abs_le.mpr ⟨hx'.1.le, by linarith [hx'.2]⟩)
  let fC := fun t : ℝ => (f t : ℂ)
  have hf : AppendixProfile ξ fC := ⟨Complex.ofRealCLM.contDiff.comp hd,
    HasCompactSupport.intro (K := Set.Icc (-ξ) ξ) isCompact_Icc (fun t ht => by
      simp [fC, hf0 t (lt_of_not_ge fun h => ht (abs_le.mp h))]),
    fun t ht => by simp [fC, hf0 t ht]⟩
  have B := appendixBand_of_angularProfile hξ.le hf α β
  have hwideB := appendixBand_of_angularProfile (hξ.trans hξΞ).le
    (show AppendixProfile Ξ fC from ⟨hf.smooth,hf.compact,fun t ht => hf.support t (hξΞ.trans ht)⟩) α β
  have hneg := Fh_neg_of_positive_profile (α := α) (β := β) hξ.le hf hd.continuous
    (fun t => (hr ⟨t,rfl⟩).1) (by rw [hexp]; exact hRN.le : Real.exp ξ ≤ N) hhalf
    (show y ∈ S from ⟨hy,hy'⟩) (by rw [hfy]; norm_num)
  refine ⟨_,_,hwideB,?_⟩
  rw [KquadFormBlockC_closed_form B hα hβ hα' hβ' hab, appendixProfileOfDensity_appendixDensity, neg_ne_zero]
  rw [tsum_eq_single 0]
  · simp only [zero_add, one_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr singularSeries_pos'.ne') (Complex.ofReal_ne_zero.mpr hneg.ne)
  · intro k hk
    have hk' : 2 ≤ k+1 := by omega
    have hm : 2*N ≤ (k+1)*N := Nat.mul_le_mul_right N hk'
    have hm' : ((2*N : ℕ) : ℝ) ≤ (((k+1)*N : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at hm'
    rw [Fh_eq_zero_of_exp_le hξ.le (by rw [hexp]; push_cast; linarith), Complex.ofReal_zero, mul_zero]

end BandCollapse
