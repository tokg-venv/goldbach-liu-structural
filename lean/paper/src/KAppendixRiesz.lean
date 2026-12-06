/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixSharpness
import MellinModel
import Beta5
import HardyStrip

/-! # Evaluation of the Li–Liu frequency profile on the continued K kernel -/

set_option autoImplicit false
noncomputable section
namespace BandCollapse
open MeasureTheory

private def rieszPrimitive (N : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp y * (Real.sqrt (Real.exp (-y)/N) * φ (Real.exp (-y)/N))

/-- The angular Fourier density of the Li–Liu test vector. Its numerator is
the derivative of the window primitive in the logarithmic coordinate, divided by the exponential. -/
def rieszAngularProfile (N α β : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (rieszPrimitive N φ) y /
    (Real.sqrt (2*Real.pi) * Real.exp y * hardyWeight α β y)

private theorem contDiff_rieszPrimitive {N : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (rieszPrimitive N φ) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.exp (-y)/N) := by fun_prop
  exact Real.contDiff_exp.mul ((hu.sqrt (fun y => (div_pos (Real.exp_pos _) hN).ne')).mul (hφ.comp hu))

private theorem contDiff_rieszAngularProfile {N α β : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (rieszAngularProfile N α β φ) := by
  apply ((contDiff_infty_iff_deriv.mp (contDiff_rieszPrimitive hN hφ)).2).div
  · unfold hardyWeight
    fun_prop
  · intro x
    exact (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)) (hardyWeight_pos ..)).ne'

private theorem rieszPrimitive_zero {N Ξ : ℝ} {φ : ℝ → ℝ} (hN : 3 ≤ N)
    (hband : 2*N/3 ≤ Real.exp Ξ)
    (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0) {y : ℝ}
    (hy : y ≤ -Ξ ∨ Ξ ≤ y) : rieszPrimitive N φ y = 0 := by
  have hN0 : 0 < N := by linarith
  have hΞ : 0 ≤ Ξ := Real.one_le_exp_iff.mp (by linarith)
  have hzero : φ (Real.exp (-y)/N) = 0 := by
    apply hs
    rcases hy with hy | hy
    · have hz := Real.exp_le_exp.mpr (show Ξ ≤ -y by linarith)
      exact fun h => (not_lt.mpr ((le_div_iff₀ hN0).2 (by linarith))) h.2
    · have hz := Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith)
      exact fun h => (not_lt.mpr ((div_le_iff₀ hN0).2 (by linarith))) h.1
  simp [rieszPrimitive,hzero]

theorem appendixProfile_rieszAngularProfile {N Ξ α β : ℝ} {φ : ℝ → ℝ}
    (hN : 3 ≤ N) (hband : 2*N/3 ≤ Real.exp Ξ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0) :
    AppendixProfile Ξ (fun y => (rieszAngularProfile N α β φ y : ℂ)) := by
  have ht : tsupport (rieszPrimitive N φ) ⊆ Set.Icc (-Ξ) Ξ := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    by_contra hout
    have hor : y ≤ -Ξ ∨ Ξ ≤ y := by
      by_cases h : y ≤ -Ξ
      · exact Or.inl h
      · exact Or.inr (le_of_not_ge fun h' => hout ⟨(lt_of_not_ge h).le,h'⟩)
    exact hy (rieszPrimitive_zero hN hband hs hor)
  have hz (y : ℝ) (hy : y ∉ Set.Icc (-Ξ) Ξ) : rieszAngularProfile N α β φ y = 0 := by
    unfold rieszAngularProfile
    rw [deriv_of_notMem_tsupport (fun h => hy (ht h)), zero_div]
  exact ⟨Complex.ofRealCLM.contDiff.comp (contDiff_rieszAngularProfile (α := α) (β := β) (by linarith : 0<N) hφ),
    HasCompactSupport.intro (K := Set.Icc (-Ξ) Ξ) isCompact_Icc (fun y hy => by simp [hz y hy]),
    fun y hy => by rw [hz y (fun h => not_le.mpr hy (abs_le.mpr h)), Complex.ofReal_zero]⟩

private theorem Lplus_riesz_of_profile {N Ξ α β x : ℝ} {φ : ℝ → ℝ}
    (hN0 : 0 < N) (hΞ : 0 ≤ Ξ) (hab : α ≠ β) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hf : AppendixProfile Ξ (fun y => (rieszAngularProfile N α β φ y : ℂ)))
    (hzero : φ (Real.exp Ξ/N) = 0) (hx : 0 < x) :
    Lplus Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) x = PhiOf φ (x/N) := by
  have hedge : rieszPrimitive N φ (-Ξ) = 0 := by simp [rieszPrimitive,hzero]
  have hp := contDiff_rieszPrimitive hN0 hφ
  have hc := (contDiff_rieszAngularProfile (α := α) (β := β) hN0 hφ).continuous
  have hπ := Real.sqrt_pos.mpr (show 0 < 2*Real.pi by positivity)
  rw [Lplus_eq_log_primitive hΞ hf]
  simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal, ← Complex.ofReal_sum, PhiOf]
  norm_cast
  rw [← intervalIntegral.integral_finsetSum (s := ({α, β} : Finset ℝ))
    (f := fun σ y => rieszAngularProfile N α β φ y * Real.exp ((1+2*σ)*y)) (fun σ _ => (hc.mul (by fun_prop)).intervalIntegrable _ _)]
  have heq (y : ℝ) : ∑ σ ∈ ({α, β} : Finset ℝ), rieszAngularProfile N α β φ y * Real.exp ((1+2*σ)*y)
      = (Real.sqrt (2*Real.pi))⁻¹ * deriv (rieszPrimitive N φ) y := by
    simp only [Finset.sum_pair hab, rieszAngularProfile, hardyWeight]
    have hw := (hardyWeight_pos α β y).ne'
    unfold hardyWeight at hw
    simp only [add_mul, one_mul, Real.exp_add]
    field_simp [hπ.ne', (Real.exp_pos y).ne', hw]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
    (fun y _ => hp.differentiable (by simp) y)
    ((contDiff_infty_iff_deriv.mp hp).2.continuous.intervalIntegrable _ _),
    hedge, sub_zero]
  simp only [rieszPrimitive, neg_neg, Real.exp_neg, Real.exp_log hx]
  field_simp [hπ.ne', hx.ne']


/-- The two contour lines recover the physical window exactly at every positive scale,
including both endpoints of its support. -/
theorem Lplus_rieszAngularProfile {N Ξ α β x : ℝ} {φ : ℝ → ℝ}
    (hN : 3 ≤ N) (hband : 2*N/3 ≤ Real.exp Ξ) (hab : α ≠ β)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0)
    (hx : 0 < x) :
    Lplus Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) x = PhiOf φ (x/N) := by
  have hN0 : 0 < N := by linarith
  have hΞ : 0 ≤ Ξ := Real.one_le_exp_iff.mp (by linarith)
  apply Lplus_riesz_of_profile hN0 hΞ hab hφ (appendixProfile_rieszAngularProfile hN hband hφ hs) _ hx
  apply hs
  intro h
  have he := (div_lt_iff₀ hN0).mp h.2
  linarith

/-- The derivative representation has numerator exactly Φ(u) − u Φ′(u)
in the usual hardyWeight normalization. -/
theorem rieszAngularProfile_eq_window {N α β : ℝ} {φ : ℝ → ℝ} (hN : 0 < N)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) :
    let u := Real.exp (-y)/N
    let Φ := fun t : ℝ => Real.sqrt t * φ t
    rieszAngularProfile N α β φ y =
      (Φ u - u * deriv Φ u) / (Real.sqrt (2*Real.pi) * hardyWeight α β y) := by
  dsimp only
  let u := Real.exp (-y)/N
  let Φ := fun t : ℝ => Real.sqrt t * φ t
  have hu : 0 < u := div_pos (Real.exp_pos _) hN
  have hdΦ : DifferentiableAt ℝ Φ u := ((Real.hasDerivAt_sqrt hu.ne').differentiableAt).mul
    (hφ.differentiable (by simp) u)
  have hd := (Real.hasDerivAt_exp y).mul
    (hdΦ.hasDerivAt.comp y (((hasDerivAt_id y).neg.exp).div_const N))
  have hder : deriv (rieszPrimitive N φ) y = Real.exp y * (Φ u - u * deriv Φ u) := by
    calc
      _ = _ := hd.deriv
      _ = _ := by change Real.exp y * Φ u + Real.exp y * (deriv Φ u * (Real.exp (-y) * -1 / N)) = _; dsimp only [u]; ring
  change deriv (rieszPrimitive N φ) y / _ = (Φ u - u * deriv Φ u) / _
  rw [hder]
  field_simp [(Real.exp_pos y).ne', (hardyWeight_pos α β y).ne',
    (Real.sqrt_pos.mpr (show 0 < 2*Real.pi by positivity)).ne']

private theorem weightedLplus_riesz {N Ξ α β x : ℝ} {φ : ℝ → ℝ}
    (hN : 3 ≤ N) (hband : 2*N/3 ≤ Real.exp Ξ) (hab : α ≠ β)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0) :
    weightedLplus Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) x =
      ((φ (x/N) / Real.sqrt N : ℝ) : ℂ) := by
  have hN0 : 0 < N := by linarith
  by_cases hx : 0 < x
  · rw [weightedLplus_eq_cpow_mul hx, Lplus_rieszAngularProfile hN hband hab hφ hs hx]
    have hp : (x : ℂ) ^ (-(1/2 : ℂ)) = (Real.sqrt x : ℂ)⁻¹ := by
      rw [Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]
      push_cast
      rfl
    rw [hp, PhiOf, Real.sqrt_div hx.le, Complex.ofReal_div, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne',
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN0).ne']
  · rw [weightedLplus_eq_zero_of_nonpos (le_of_not_gt hx),
      hs (x/N) (fun h => by linarith [h.1,div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hN0.le])]
    simp

/-- For the Li–Liu window the translate and convolution at N have the exact
values in the appendix; symmetry of the real window supplies the square. -/
theorem riesz_scale_values {N Ξ α β : ℝ} {φ : ℝ → ℝ}
    (hN : 3 ≤ N) (hband : 2*N/3 ≤ Real.exp Ξ) (hab : α ≠ β)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0)
    (hsym : ∀ u, φ u = φ (1-u)) :
    let ψ := fun y => (rieszAngularProfile N α β φ y : ℂ)
    I1 Ξ α β ψ N = 0 ∧ I3 Ξ α β ψ N = (cphi φ : ℂ) ∧ Fh Ξ α β ψ N = -cphi φ := by
  dsimp only
  have hN0 : 0 < N := by linarith
  have hw := fun x => weightedLplus_riesz (x := x) hN hband hab hφ hs
  have hi : I1 Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) N = 0 := by
    unfold I1
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [Lplus_rieszAngularProfile hN hband hab hφ hs (add_pos hx hN0), PhiOf]
    rw [hs _ (fun h => by linarith [(div_lt_iff₀ hN0).mp h.2,show 0 < x from hx])]
    simp
  refine ⟨hi, ?_⟩
  suffices hI : I3 Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) N = (cphi φ : ℂ) by
    exact ⟨hI,by simp [Fh, hi, hI]⟩
  rw [I3_eq_integral_weightedLplus]
  simp_rw [hw, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  congr 1
  have heq (x : ℝ) : φ (x/N)/Real.sqrt N * (φ ((N-x)/N)/Real.sqrt N) =
      N⁻¹ * (φ (x/N))^2 := by
    rw [sub_div, div_self hN0.ne', ← hsym, div_mul_div_comm, Real.mul_self_sqrt hN0.le]
    ring
  simp_rw [heq]
  rw [integral_const_mul, Measure.integral_comp_div (fun u => (φ u)^2) N, abs_of_pos hN0,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul, cphi]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [hs u (fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩)]
  norm_num


private theorem Fh_riesz_at_multiple {N Ξ α β A : ℝ} {φ : ℝ → ℝ}
    (hN : 3 ≤ N) (hband : 2*N/3 ≤ Real.exp Ξ) (hab : α ≠ β)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0)
    (hA : 2*N ≤ A) : Fh Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) A = 0 := by
  have hN0 : 0 < N := by linarith
  have hw := fun x => weightedLplus_riesz (x := x) hN hband hab hφ hs
  rw [Fh, I1_eq_integral_weightedLplus (by linarith), I3_eq_integral_weightedLplus]
  simp_rw [hw, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hz (x : ℝ) (hm : N ≤ x) : φ (x/N) = 0 :=
    hs _ (fun h => by linarith [(div_lt_iff₀ hN0).mp h.2])
  have hleft (x : ℝ) : φ (x/N)/Real.sqrt N * (φ ((x+A)/N)/Real.sqrt N) = 0 := by
    by_cases hx : 0 ≤ x
    · simp [hz (x+A) (by linarith)]
    · simp [hs (x/N) (fun h => by linarith [(lt_div_iff₀ hN0).mp h.1])]
  have hright (x : ℝ) : φ (x/N)/Real.sqrt N * (φ ((A-x)/N)/Real.sqrt N) = 0 := by
    by_cases hx : N ≤ x
    · simp [hz x hx]
    · simp [hz (A-x) (by linarith)]
  simp [hleft,hright]

/-- Positive Hardy weights and the derivative formula produce a contour density
whose signed continued K block is exactly cφ times the singular series. -/
theorem KquadFormBlockC_riesz {N : ℕ} [NeZero N] {Ξ α β : ℝ} {φ : ℝ → ℝ}
    (hN : 3 ≤ N) (hband : 2*(N : ℝ)/3 ≤ Real.exp Ξ)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Ioo (1/3:ℝ) (2/3) → φ u = 0)
    (hsym : ∀ u, φ u = φ (1-u)) :
    KquadFormBlockC N α β (appendixContour α β (fun y => (rieszAngularProfile N α β φ y : ℂ))) = (singularSeries N : ℂ) * (cphi φ : ℂ) := by
  have hn : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have B := appendixBand_of_angularProfile (Real.one_le_exp_iff.mp (by linarith : 1 ≤ Real.exp Ξ))
    (appendixProfile_rieszAngularProfile (α := α) (β := β) hn hband hφ hs) α β
  rw [KquadFormBlockC_closed_form B hα hβ hα' hβ' hab, appendixProfileOfDensity_appendixDensity, tsum_eq_single 0]
  · simp only [zero_add, one_mul, (riesz_scale_values hn hband hab hφ hs hsym).2.2,
      Complex.ofReal_neg, mul_neg, neg_neg]
  · intro k hk
    have h2 : 2 ≤ k+1 := by omega
    have hge : 2*N ≤ (k+1)*N := Nat.mul_le_mul_right N h2
    have hm : (2:ℝ)*N ≤ (((k+1)*N : ℕ):ℝ) := by exact_mod_cast hge
    rw [Fh_riesz_at_multiple hn hband hab hφ hs hm, Complex.ofReal_zero, mul_zero]

/-- Smooth windows supported on a compact interval of positive scales
produce smooth, compactly supported two-line Riesz frequency profiles. -/
theorem rieszAngularProfile_smooth_compact {N α β a b : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (ha : 0 < a)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (rieszAngularProfile N α β φ) ∧ HasCompactSupport (rieszAngularProfile N α β φ) := by
  let S := Set.Icc (-Real.log (N*b)) (-Real.log (N*a))
  have ht : tsupport (rieszPrimitive N φ) ⊆ S := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    by_contra hout
    have hz : φ (Real.exp (-y)/N) = 0 := by
      apply hs
      intro hu
      have h1 : N*a ≤ Real.exp (-y) := by simpa only [mul_comm N] using (le_div_iff₀ hN).mp hu.1
      have h2 : Real.exp (-y) ≤ N*b := by simpa only [mul_comm N] using (div_le_iff₀ hN).mp hu.2
      have H1 := Real.log_le_log (mul_pos hN ha) h1
      have H2 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at H1 H2
      exact hout ⟨by linarith,by linarith⟩
    exact hy (by simp [rieszPrimitive,hz])
  refine ⟨contDiff_rieszAngularProfile hN hφ, HasCompactSupport.intro (K := S) isCompact_Icc ?_⟩
  intro y hy
  unfold rieszAngularProfile
  rw [deriv_of_notMem_tsupport (fun h => hy (ht h)),zero_div]

/-- Every window of compact positive support has a frequency cutoff above
which its two contour lines recover the same physical test at every scale. -/
theorem exists_riesz_window_band {N α β a b : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (ha : 0 < a) (hab : α ≠ β) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Ξ ≥ B,
      AppendixProfile Ξ (fun y => (rieszAngularProfile N α β φ y : ℂ)) ∧
      ∀ x : ℝ, 0 < x → Lplus Ξ α β (fun y => (rieszAngularProfile N α β φ y : ℂ)) x = PhiOf φ (x/N) := by
  let g := rieszAngularProfile N α β φ
  obtain ⟨hsm,hc⟩ := rieszAngularProfile_smooth_compact (α := α) (β := β) hN ha hφ hs
  obtain ⟨C,hC⟩ := hc.bddAbove_image (show ContinuousOn (fun y : ℝ => |y|) (tsupport g) from continuous_abs.continuousOn)
  let B := max (max 0 C) (Real.log (N*(max b 0+1)))
  refine ⟨B,(le_max_left 0 C).trans (le_max_left _ _),?_⟩
  intro Ξ hΞ
  have h0 : 0 ≤ Ξ := ((le_max_left 0 C).trans (le_max_left _ _)).trans hΞ
  have hprof : AppendixProfile Ξ (fun y => (g y : ℂ)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hsm, hc.comp_left (show Complex.ofReal 0=0 by rfl),?_⟩
    intro y hy
    have hy' : y ∉ tsupport g := fun h => (not_le.mpr hy)
      ((hC ⟨y,h,rfl⟩).trans (((le_max_right 0 C).trans (le_max_left _ _)).trans hΞ))
    rw [image_eq_zero_of_notMem_tsupport hy',Complex.ofReal_zero]
  have he : N*(max b 0+1) ≤ Real.exp Ξ := by
    have hm := Real.exp_le_exp.mpr ((le_max_right (max 0 C) _).trans hΞ)
    rwa [Real.exp_log (by positivity : 0 < N*(max b 0+1))] at hm
  have hedge : φ (Real.exp Ξ/N) = 0 := by
    apply hs
    intro hu
    have hlu := (div_le_iff₀ hN).mp hu.2
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left b 0) hN.le]
  exact ⟨hprof,fun x hx => Lplus_riesz_of_profile hN h0 hab hφ hprof hedge hx⟩

end BandCollapse
