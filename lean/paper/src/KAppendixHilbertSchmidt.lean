/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourIntegrableK
import Contour
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.LpSpace

/-! # Mean-square zeta bound and Hilbert–Schmidt integrability of the K kernel -/

set_option autoImplicit false
noncomputable section
open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap
namespace BandCollapse

/-- On the intersection of L¹ and L² the integral Fourier transform agrees
almost everywhere with the unitary L² Fourier transform. -/
theorem fourierIntegral_ae_eq_Lp {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    𝓕 f =ᵐ[volume] ⇑(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (h2.toLp f)
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  have he : (𝓕 f) =ᵐ[volume] F :=
    ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable ((Lp.memLp F).locallyIntegrable (by norm_num)) (by
      intro g hg hgc
      let G := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by rfl)).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hg)
      have hd := congrArg (fun d : TemperedDistribution ℝ ℂ => d G)
        (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
      have hi : ∫ x, (𝓕 G) x • f x = ∫ x, G x • 𝓕 f x := by
        simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
          (ContinuousLinearMap.lsmul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
          continuous_inner G.integrable h1
      change (∫ x, g x • 𝓕 f x) = ∫ x, g x • F x
      have hG (x : ℝ) (z : ℂ) : g x • z = G x • z := by simp [G, Complex.real_smul]
      simp_rw [hG]
      rw [← hi, ← hd]
      exact integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hx]))
  exact he

private def fractLogWeight (a u : ℝ) : ℂ := Real.exp (a*u) • fractInd (Real.exp (-u))

private theorem fractLogWeight_measurable (a : ℝ) : Measurable (fractLogWeight a) := by
  have hf : Measurable fractInd := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Complex.continuous_ofReal.measurable.comp measurable_fract) measurable_const
  exact (by fun_prop : Measurable (fun u : ℝ => Real.exp (a*u))).smul (hf.comp (by fun_prop))

private theorem norm_fractLogWeight_le (a u : ℝ) : ‖fractLogWeight a u‖ ≤
    (Set.Iic (0:ℝ)).indicator (fun v => Real.exp (a*v)) u := by
  by_cases hu : u < 0
  · rw [Set.indicator_of_mem (show u ∈ Set.Iic (0:ℝ) from hu.le)]
    have h := Real.one_lt_exp_iff.mpr (show 0 < -u by linarith)
    simp only [fractLogWeight,fractInd,ite_eq_left_iff.mpr (fun h' => (h' h).elim),norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_real,Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Int.fract_lt_one _).le
  · have h := Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)
    simp only [fractLogWeight,fractInd,ite_eq_right_iff.mpr (fun ho => (h.not_gt ho).elim),smul_zero,norm_zero]
    exact Set.indicator_nonneg (fun v _ => (Real.exp_pos _).le) u

/-- The Euler–Maclaurin fractional-part remainder on a vertical line is in L².
Mellin–Fourier inversion here uses Plancherel only in the forward direction. -/
theorem memLp_zetaFractInt_onLine {a : ℝ} (ha : 0 < a) :
    MemLp (fun t => zetaFractInt (onLine a t)) 2 := by
  have hi (b : ℝ) (hb : 0 < b) : Integrable ((Set.Iic (0:ℝ)).indicator (fun x => Real.exp (b*x))) :=
    (integrableOn_exp_mul_Iic hb 0).integrable_indicator measurableSet_Iic
  have hf1 : Integrable (fractLogWeight a) := (hi a ha).mono'
    (fractLogWeight_measurable a).aestronglyMeasurable (ae_of_all _ (norm_fractLogWeight_le a))
  have hf2 : MemLp (fractLogWeight a) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (fractLogWeight_measurable a).aestronglyMeasurable).2
    apply (hi (2*a) (by linarith)).mono' (by fun_prop (disch := exact fractLogWeight_measurable _))
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ((Set.Iic (0:ℝ)).indicator (fun x => Real.exp (a*x)) u)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_fractLogWeight_le a u) _
      _ = _ := by
        by_cases hu : u ∈ Set.Iic (0:ℝ)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, sq, ← Real.exp_add]
          congr 1; ring
        · simp [Set.indicator_of_notMem hu]
  have hF : MemLp (𝓕 (fractLogWeight a)) 2 :=
    (memLp_congr_ae (fourierIntegral_ae_eq_Lp hf1 hf2)).2 (Lp.memLp (𝓕 (hf2.toLp _) : Lp ℂ 2 volume))
  have he (t : ℝ) : zetaFractInt (onLine a t) = 𝓕 (fractLogWeight a) (t / (-(2*Real.pi))) := by
    rw [zetaFractInt_eq_mellin, mellin_eq_fourier]
    rw [show (-(onLine a t)).re = -a by simp [onLine],
      show (-(onLine a t)).im = -t by simp [onLine], neg_neg, neg_div, div_neg]
    rfl
  have hm : Continuous (fun t => zetaFractInt (onLine a t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (differentiableAt_zetaFractInt (by simpa [onLine] using ha : 0 < (onLine a t).re)).continuousAt.comp
      (by unfold onLine; fun_prop)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  simp_rw [he]
  exact ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF).comp_div (neg_ne_zero.mpr (by positivity : 2*Real.pi ≠ 0))


private def zetaQuotient (a t : ℝ) : ℂ :=
  (onLine a t - 1)⁻¹ - zetaFractInt (onLine a t)

private theorem zeta_eq_line_mul_quotient {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : ℝ) :
    riemannZeta (onLine a t) = onLine a t * zetaQuotient a t := by
  have hn : onLine a t ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [onLine] at this; linarith
  rw [riemannZeta_eq_zetaEM (by simpa [onLine]) hn]
  simp [zetaEM, zetaQuotient, mul_sub, div_eq_mul_inv]

private theorem memLp_zetaQuotient {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    MemLp (zetaQuotient a) 2 := by
  have hres : MemLp (fun t => (onLine a t - 1)⁻¹) 2 := by
    apply (memLp_lineKernel (sigma := -a) (by linarith) 1).congr_norm
    · exact (by unfold onLine; fun_prop : Measurable (fun t => (onLine a t - 1)⁻¹)).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_lineKernel, show onLine a t - 1 = -starRingEnd ℂ ((1 + (-a : ℝ) : ℂ) + t*Complex.I) by
        simp [onLine]; ring]
      rw [norm_inv, norm_inv, norm_neg, RCLike.norm_conj]
  exact hres.sub (memLp_zetaFractInt_onLine ha)

/-- The tensor product of two square-integrable functions is square-integrable. -/
theorem memLp_two_mul_prod {E : Type*} [RCLike E] {f g : ℝ → E} (hf : MemLp f 2) (hg : MemLp g 2) :
    MemLp (fun p : ℝ × ℝ => f p.1 * g p.2) 2 ((volume : Measure ℝ).prod volume) := by
  have hm := (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ)))).mul
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)))
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simpa only [Pi.mul_apply, Function.comp_apply, norm_mul, mul_pow] using
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).mul_prod
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)

private def invLineNorm (σ t : ℝ) : ℝ := ‖(1 + onLine σ t)⁻¹‖

private theorem memLp_invLineNorm {σ : ℝ} (hσ : 0 < σ) : MemLp (invLineNorm σ) 2 := by
  unfold invLineNorm
  simpa [norm_lineKernel, onLine, add_assoc] using
    (memLp_lineKernel (sigma := σ) (by linarith) 1).norm

private theorem norm_sum_div_lines {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    ‖s+z‖ / (‖1+s‖*‖1+z‖) ≤ 2*(‖(1+s)⁻¹‖+‖(1+z)⁻¹‖) := by
  have h (v : ℂ) (hv : 0 < v.re) : 1 ≤ ‖1+v‖ := by
    have he := Complex.re_le_norm (1+v)
    rw [Complex.add_re, Complex.one_re] at he; linarith
  have hb (v : ℂ) (hv : 0 < v.re) : ‖v‖ ≤ 2*‖1+v‖ := by
    have he := norm_sub_le (1+v) 1
    rw [add_sub_cancel_left, norm_one] at he
    linarith [h v hv]
  have hs0 := zero_lt_one.trans_le (h s hs)
  have hz0 := zero_lt_one.trans_le (h z hz)
  rw [div_le_iff₀ (mul_pos hs0 hz0)]
  simp only [norm_inv]
  field_simp [hs0.ne',hz0.ne']
  linarith [norm_add_le s z, hb s hs, hb z hz]


private theorem memLp_line_envelope {α β : ℝ} {Q : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hQ : MemLp Q 2) : MemLp (fun p : ℝ × ℝ =>
      invLineNorm α p.1 * Q (p.1-p.2) + Q (p.1-p.2) * invLineNorm β p.2) 2
        ((volume : Measure ℝ).prod volume) := by
  have hQneg : MemLp (fun v => Q (-v)) 2 := hQ.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hleft := memLp_two_mul_prod (memLp_invLineNorm hα) hQneg
  have hright := memLp_two_mul_prod hQ (memLp_invLineNorm hβ)
  have h1 : MemLp (fun p : ℝ × ℝ => invLineNorm α p.1 * Q (-(p.2-p.1))) 2
      ((volume : Measure ℝ).prod volume) :=
    hleft.comp_measurePreserving (measurePreserving_prod_sub (volume : Measure ℝ) volume)
  have h2 : MemLp (fun p : ℝ × ℝ => Q (p.1-p.2) * invLineNorm β p.2) 2
      ((volume : Measure ℝ).prod volume) :=
    hright.comp_measurePreserving (measurePreserving_sub_prod (volume : Measure ℝ) volume)
  simp only [neg_sub] at h1
  exact h1.add h2

private theorem KkernelC_line_envelope {N : ℕ} [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    ∃ D : ℝ, ∀ t u, ‖KkernelC N (onLine α t) (onLine β u)‖ ≤ D *
      (invLineNorm α t * ‖zetaQuotient (α+β) (t-u)‖ + ‖zetaQuotient (α+β) (t-u)‖ * invLineNorm β u) := by
  let a := α+β
  have ha : 0 < a := add_pos hα hβ
  have ha' : a < 1 := by dsimp [a]; linarith
  let Q := fun v => ‖zetaQuotient a v‖
  obtain ⟨P, hP, hp⟩ := norm_PNprod_le N ha
  obtain ⟨K, hK, hk⟩ := norm_KminusG_uniform_two hα hβ hα' hβ'
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let C := (N:ℝ)^(-a) * ‖(singularSeries N : ℂ)‖ * P * K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨2*C, fun t u => ?_⟩
  let s := onLine α t
  let z := starRingEnd ℂ (onLine β u)
  let w := s+z
  have hw : w = onLine a (t-u) := by
    apply Complex.ext <;> simp [w,s,z,onLine,a]
    ring
  have hwre : w.re = a := by simp [hw,onLine]
  have hnp : ‖(N:ℂ)^(-w)‖ = (N:ℝ)^(-a) := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    simp [hwre]
  have hkg : ‖KminusG s z‖ ≤ K := by simpa [s,z,onLine] using hk t (-u)
  have hz : riemannZeta w = w*zetaQuotient a (t-u) := by
    rw [hw]; exact zeta_eq_line_mul_quotient ha ha' _
  have hr := norm_sum_div_lines (s := s) (z := z) (by simpa [s,onLine]) (by simpa [z,onLine])
  have hzi : ‖(1+z)⁻¹‖ = invLineNorm β u := by
    unfold invLineNorm
    rw [show 1+z = starRingEnd ℂ (1+onLine β u) by simp [z], norm_inv, RCLike.norm_conj, norm_inv]
  rw [hzi] at hr
  change ‖-((N:ℂ)^(-w)*((singularSeries N : ℂ)*riemannZeta w*PNprod N w)*KminusG s z) /
    ((1+s)*(1+z))‖ ≤ 2*C*(invLineNorm α t * Q (t-u) + Q (t-u) * invLineNorm β u)
  rw [hz, norm_div,norm_neg]
  simp only [norm_mul,hnp]
  calc
    _ = ((N:ℝ)^(-a) * ‖(singularSeries N : ℂ)‖ * ‖PNprod N w‖ * ‖KminusG s z‖) *
          Q (t-u) * (‖s+z‖ / (‖1+s‖*‖1+z‖)) := by unfold Q w; ring
    _ ≤ C * Q (t-u) * (2*(invLineNorm α t+invLineNorm β u)) := by
      dsimp only [C]
      gcongr
      · exact hp w hwre.ge
      · exact hr
    _ = _ := by ring

/-- The continued weighted K kernel is Hilbert–Schmidt on each pair of contour
lines, including coinciding lines. The zeta factor uses the L² mean-square
bound for its Euler–Maclaurin remainder. -/
theorem memLp_KkernelC_two {N : ℕ} [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    MemLp (fun p : ℝ × ℝ => KkernelC N (onLine α p.1) (onLine β p.2)) 2 ((volume : Measure ℝ).prod volume) := by
  obtain ⟨D,hD⟩ := KkernelC_line_envelope (N := N) hα hβ hα' hβ'
  have he := memLp_line_envelope hα hβ
    (memLp_zetaQuotient (a := α+β) (by linarith) (by linarith)).norm
  exact (he.const_mul D).mono' (continuous_KkernelC_onLines hα hβ hα' hβ').aestronglyMeasurable
    (ae_of_all _ (fun p => hD p.1 p.2))

end BandCollapse
