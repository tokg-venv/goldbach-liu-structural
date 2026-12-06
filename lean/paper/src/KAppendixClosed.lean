/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixMellinFormula
import H0Seven12Shift
import ContourShiftMellin

/-! # Mellin contour shift and the continued K closed form (Appendix K, Lemma C) -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace BandCollapse

/-- Cubic decay in the unscaled imaginary coordinate, including bounded frequencies. -/
theorem FhMellin_cubic_decay {Ξ α β a b : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖FhMellin Ξ α β f (onLine σ t)‖ ≤ C / (1+|t|)^3 := by
  obtain ⟨C, hC⟩ := FhMellin_strip_decay (α := α) (β := β) hΞ hf ha hab 3
  let B := 8+(4*Real.pi)^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B*max C 0, by positivity, fun σ hσ t => ?_⟩
  have hb := hC (onLine σ t) (by simpa [onLine] using hσ)
  simp only [onLine, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
    abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)] at hb
  let x := |t|/(2*Real.pi)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxx : 2*Real.pi*x = |t| := by dsimp [x]; field_simp
  have hd : (1+|t|)^3 ≤ B*(1+x^3) := by
    by_cases ht : |t| ≤ 1
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|t|) (by linarith : 1+|t| ≤ 2) 3
      have h8 : (8:ℝ) ≤ B := by dsimp [B]; linarith [pow_nonneg (by positivity : 0 ≤ 4*Real.pi) 3]
      exact h.trans (by norm_num; nlinarith [mul_nonneg hB (pow_nonneg hx 3)])
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|t|) (by linarith : 1+|t| ≤ 2*|t|) 3
      have he : (2*|t|)^3 = (4*Real.pi)^3 * x^3 := by rw [← hxx]; ring
      rw [he] at h
      exact h.trans (by dsimp [B]; nlinarith [pow_nonneg hx 3, pow_nonneg (by positivity : 0 ≤ 4*Real.pi) 3])
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  calc
    _ ≤ (B*(1+x^3))*‖FhMellin Ξ α β f (onLine σ t)‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) hB

/-- The integrand of the continued single-line K formula. -/
def KscaleMellinIntegrand (N : ℕ) (Ξ α β : ℝ) (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  FhMellin Ξ α β f w * (N : ℂ)^(-w) * SNc N w

private theorem differentiableAt_nat_pow_neg {N : ℕ} (hN : 0 < N) (w : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (N : ℂ)^(-z)) w :=
  (differentiableAt_id.neg : DifferentiableAt ℂ (fun z : ℂ => -z) w).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))

private def removedMellinIntegrand (N : ℕ) (Ξ α β : ℝ) (f : ℝ → ℂ) :=
  Function.update (KscaleMellinIntegrand N Ξ α β f) 1
    (deriv (FhMellin Ξ α β f) 1 * (N : ℂ)^(-(1 : ℂ)) * (singularSeries N : ℂ) * PNprod N 1)

private theorem holomorphic_removedMellinIntegrand {N : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    DifferentiableOn ℂ (removedMellinIntegrand N Ξ α β f) {w : ℂ | 0 < w.re} := by
  let φ := FhMellin Ξ α β f
  have hd {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ φ w := differentiableAt_FhMellin hΞ hf hw
  have hφ : φ 1 = 0 := FhMellin_one hΞ hf
  have hU : {w : ℂ | 0 < w.re} ∈ 𝓝 (1:ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU]
  constructor
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have hbase : DifferentiableAt ℂ (KscaleMellinIntegrand N Ξ α β f) w :=
      ((hd hw.1).mul (differentiableAt_nat_pow_neg hN w)).mul
        (((differentiableAt_const _).mul (differentiableAt_riemannZeta hw.2)).mul (PNprod_differentiableAt hw.1))
    exact hbase.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_ne.mem_nhds hw.2) fun z hz =>
      Function.update_of_ne hz _ _)
  · let L := deriv φ 1 * (N : ℂ)^(-(1 : ℂ)) * (singularSeries N : ℂ) * PNprod N 1
    have hlim := (((((hasDerivAt_iff_tendsto_slope.mp (hd (w := 1) (by norm_num)).hasDerivAt).mul
      riemannZeta_residue_one).mul ((differentiableAt_nat_pow_neg hN 1).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).mul_const (singularSeries N : ℂ)).mul
        ((PNprod_differentiableAt (N := N) (s := 1) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have he : Tendsto (KscaleMellinIntegrand N Ξ α β f) (𝓝[≠] 1) (𝓝 L) := by
      simp only [mul_one] at hlim
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z ≠ 1 := hz
      simp only [slope_def_field, hφ, sub_zero, KscaleMellinIntegrand, SNc]
      dsimp only [φ]
      field_simp [sub_ne_zero.mpr hne]
    exact continuousAt_update_same.mpr he

/-- The zero of the profile Mellin transform cancels the zeta pole, allowing a
shift from the open critical strip to every line to the right of one. -/
theorem KscaleMellin_shift {N : ℕ} {Ξ α β a b : ℝ} {f : ℝ → ℂ} (hN : 0 < N)
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) :
    (∫ t : ℝ, KscaleMellinIntegrand N Ξ α β f (onLine a t)) =
      ∫ t : ℝ, KscaleMellinIntegrand N Ξ α β f (onLine b t) := by
  have hab := (ha'.trans hb).le
  obtain ⟨C, hC, hF⟩ := FhMellin_cubic_decay (α := α) (β := β) hΞ hf ha hab
  obtain ⟨D, hD, hS⟩ := norm_SN_analytic_strip_le N (b := b) ha
  let V := removedMellinIntegrand N Ξ α β f
  have hV {w : ℂ} (hw : w ≠ 1) : V w = KscaleMellinIntegrand N Ξ α β f w :=
    Function.update_of_ne hw _ _
  have hc := vertical_contour_shift (g := V) ha hab (mul_nonneg hC hD.le)
    (holomorphic_removedMellinIntegrand hN hΞ hf)
  have H := hc (by
    intro σ hσ t ht
    let w := onLine σ t
    have hw : w ≠ 1 := by
      intro h
      have h' := congrArg Complex.im h
      simp [w, onLine] at h'
      norm_num [h'] at ht
    change ‖V w‖ ≤ _
    rw [hV hw, KscaleMellinIntegrand, norm_mul, norm_mul]
    have hn : ‖(N : ℂ)^(-w)‖ ≤ 1 := norm_mellin_pow_le hN σ t (ha.trans_le hσ.1)
    calc
      _ ≤ (C/(1+|t|)^3 * 1) * (D*(1+|t|)) := by
        exact mul_le_mul (mul_le_mul (hF _ hσ t) hn (norm_nonneg _) (by positivity))
          (hS σ hσ t ht) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp)
  have he (σ : ℝ) (hσ : σ ≠ 1) (t : ℝ) : V (onLine σ t) = KscaleMellinIntegrand N Ξ α β f (onLine σ t) :=
    hV (fun h => hσ (by simpa [onLine] using congrArg Complex.re h))
  change (∫ t : ℝ, V (onLine a t)) = ∫ t : ℝ, V (onLine b t) at H
  simpa only [he _ ha'.ne, he _ hb.ne'] using H

/-- To the right of one, termwise Mellin inversion of the density gives the
singular-series values times the model at positive integer multiples of N. -/
theorem KscaleMellin_right_eq_sum {N : ℕ} {Ξ α β σ : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (hσ : 1 < σ) :
    (1/(2*Real.pi) : ℝ) • (∫ t : ℝ, KscaleMellinIntegrand N Ξ α β f (onLine σ t)) =
      ∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) * (Fh Ξ α β f (((k+1)*N : ℕ) : ℝ) : ℂ) := by
  let W := onLine σ
  let φ := fun t => FhMellin Ξ α β f (W t)
  let m := fun k : ℕ => (k+1)*N
  let a := fun k => (singularSeries (m k) : ℂ)
  let J := fun t => ((1/(2*Real.pi) : ℝ) : ℂ) * φ t
  let F := fun k t => a k * ((m k : ℂ)^(-W t) * J t)
  have hφ : Integrable φ := verticalIntegrable_FhMellin hΞ hf (zero_lt_one.trans hσ)
  have hJ : Integrable J := hφ.const_mul _
  have hW (t : ℝ) : (W t).re = σ := by simp [W, onLine]
  have hm (k : ℕ) : 0 < m k := Nat.mul_pos (Nat.succ_pos _) hN
  let b := fun k : ℕ => ‖a k‖ * (k+1 : ℝ)^(-σ)
  have hb : Summable b := by
    simpa only [b, a, m, Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ite_false] using
      ((summable_nat_add_iff 1).2 (summable_SN_coeff hN hσ))
  have hpow (k : ℕ) (t : ℝ) : (m k : ℂ)^(-W t) = (k+1 : ℂ)^(-W t) * (N : ℂ)^(-W t) := by
    simpa only [m, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using Complex.natCast_mul_natCast_cpow (k+1) N (-W t)
  have hnorm (k : ℕ) (t : ℝ) : ‖F k t‖ ≤ b k * ‖J t‖ := by
    simp only [F, hpow, norm_mul, b]
    have hx : (k+1 : ℂ) = ((k+1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hx, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, hW]
    have hn := norm_mellin_pow_le hN σ t (zero_lt_one.trans hσ)
    change ‖(N : ℂ)^(-W t)‖ ≤ 1 at hn
    calc
      _ = (‖a k‖ * (k+1 : ℝ)^(-σ) * ‖J t‖) * ‖(N:ℂ)^(-W t)‖ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hn
  have hi (k : ℕ) : Integrable (F k) := by
    apply (hJ.norm.const_mul (b k)).mono' _ (ae_of_all _ (hnorm k))
    have hcont : Continuous (fun z : ℂ => (m k : ℂ)^(-z)) := continuous_iff_continuousAt.mpr
      fun z => (differentiableAt_nat_pow_neg (hm k) z).continuousAt
    have hc := hcont.comp (show Continuous W from continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact aestronglyMeasurable_const.mul (hc.aestronglyMeasurable.mul hJ.aestronglyMeasurable)
  have hs : Summable (fun k => ∫ t, ‖F k t‖) := by
    apply (hb.mul_right (∫ t, ‖J t‖)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro k
    rw [← integral_const_mul]
    exact integral_mono (hi k).norm (hJ.norm.const_mul _) (hnorm k)
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  have hinv (k : ℕ) : ∫ t, F k t = a k * (Fh Ξ α β f (m k : ℝ) : ℂ) := by
    have he (t) : F k t = a k * (((1/(2*Real.pi) : ℝ) : ℂ) * ((m k : ℂ)^(-W t) * φ t)) := by
      dsimp only [F, J]; ring
    simp only [he, integral_const_mul]
    exact congrArg (a k * ·) (mellinInv_FhMellin hΞ hf (zero_lt_one.trans hσ) (by exact_mod_cast hm k))
  have hpoint (t) : ∑' k, F k t = ((1/(2*Real.pi) : ℝ) : ℂ) * KscaleMellinIntegrand N Ξ α β f (W t) := by
    let z := fun k : ℕ => if k=0 then 0 else (singularSeries (k*N) : ℂ)*(k:ℂ)^(-W t)
    have hz (k) : z (k+1) = a k * (k+1:ℂ)^(-W t) := by simp [z,a,m]
    have hzsum : Summable (fun k => z (k+1)) := hb.of_norm_bounded fun k => by
      rw [hz, norm_mul, show (k+1:ℂ) = ((k+1:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, hW]
    have hzfull := (summable_nat_add_iff 1).mp hzsum
    have hSN : SNc N (W t) = ∑' k, z (k+1) := by
      rw [SNc, ← SN_eq_eulerProduct hN (by rwa [hW])]
      change ∑' k, z k = _
      rw [hzfull.tsum_eq_zero_add]
      simp [z]
    have he (k) : F k t = z (k+1) * ((N:ℂ)^(-W t) * J t) := by rw [hz]; dsimp only [F]; rw [hpow]; ring
    simp only [he, tsum_mul_right, KscaleMellinIntegrand, hSN, J, φ]
    ring
  rw [funext hinv] at hsum
  simpa only [hpoint, integral_const_mul, Complex.real_smul, W] using hsum.tsum_eq.symm

private theorem tendsto_abel_unit_pair : Tendsto (fun ε : ℝ => (ε, (1:ℝ))) (𝓝[>] 0) etaScaleLimit := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨hε, by simp⟩

private theorem density_abel_unit_tendsto (N : ℕ) {w : ℂ} (hw : 0 < w.re) (hw' : w.re < 1) :
    Tendsto (fun ε : ℝ => etaScaleDensity N ε 1 w) (𝓝[>] 0) (𝓝 (SNc N w)) := by
  have H := (etaScaleDensity_tendsto N hw hw').comp tendsto_abel_unit_pair
  simpa only [Function.comp_def] using H

private theorem mellin_abel_integral_limit {N : ℕ} {Ξ α β a : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, FhMellin Ξ α β f (onLine a t) * (N:ℂ)^(-onLine a t) *
      etaScaleDensity N ε 1 (onLine a t)) (𝓝[>] 0) (𝓝 (∫ t : ℝ, KscaleMellinIntegrand N Ξ α β f (onLine a t))) := by
  let W := onLine a
  have hW : Continuous W := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hre (t : ℝ) : (W t).re = a := by simp [W,onLine]
  have hw (t : ℝ) : 0 < (W t).re := by rwa [hre]
  have hw' (t : ℝ) : (W t).re < 1 := by rwa [hre]
  obtain ⟨C, hC, hF⟩ := FhMellin_cubic_decay (α := α) (β := β) hΞ hf ha le_rfl
  obtain ⟨D, hD, hd⟩ := norm_etaScaleDensity_line_le N ha ha'
  let E := C*D*(1+a)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => E*(1+t^2)⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hφ : Continuous (fun t => FhMellin Ξ α β f (W t)) := continuous_iff_continuousAt.mpr
      fun t => (differentiableAt_FhMellin hΞ hf (hw t)).continuousAt.comp hW.continuousAt
    have hn : Continuous (fun t => (N:ℂ)^(-W t)) := continuous_iff_continuousAt.mpr
      fun t => (differentiableAt_nat_pow_neg hN (W t)).continuousAt.comp hW.continuousAt
    have hq : Continuous (fun t => (2:ℂ)^(W t-1)) := by
      simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
      exact Complex.continuous_exp.comp (continuous_const.mul (hW.sub continuous_const))
    have he : Continuous (fun t => etaEps ε (W t)) :=
      (differentiableOn_etaEps (le_of_lt hε)).continuousOn.comp_continuous hW hw
    have hp : Continuous (fun t => PNprod N (W t)) := continuous_iff_continuousAt.mpr fun t =>
      (PNprod_differentiableAt (hw t)).continuousAt.comp hW.continuousAt
    have hm : Measurable (fun t => etaScaleDensity N ε 1 (W t)) :=
      measurable_const.mul (((hq.measurable.mul (measurable_const.sub
        (measurable_const.mul hq.measurable)).inv).mul he.measurable).mul hp.measurable)
    exact ((hφ.mul hn).measurable.mul hm).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply ae_of_all
    intro t
    have hWnorm : ‖W t‖ ≤ a+|t| := by
      simpa only [W,onLine,Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_mul, Complex.norm_I, mul_one]
        using norm_add_le (a:ℂ) ((t:ℂ)*Complex.I)
    have hden := hd (le_of_lt hε) (ρ := 1) zero_le_one le_rfl (hre t)
    have hD' : ‖etaScaleDensity N ε 1 (W t)‖ ≤ D*((1+a)*(1+|t|)) := hden.trans
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha.le (abs_nonneg t)]) hD)
    have hsq : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [sq_abs t, abs_nonneg t]
    change ‖FhMellin Ξ α β f (W t) * (N:ℂ)^(-W t) * etaScaleDensity N ε 1 (W t)‖ ≤ _
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (C/(1+|t|)^3 * 1) * (D*((1+a)*(1+|t|))) :=
        mul_le_mul (mul_le_mul (hF a ⟨le_rfl,le_rfl⟩ t) (norm_mellin_pow_le hN a t ha)
          (norm_nonneg _) (by positivity)) hD' (norm_nonneg _) (by positivity)
      _ = E / (1+|t|)^2 := by dsimp [E]; field_simp
      _ ≤ _ := by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hE (by positivity) hsq
  · exact integrable_inv_one_add_sq.const_mul _
  · apply ae_of_all
    intro t
    let A := FhMellin Ξ α β f (W t) * (N:ℂ)^(-W t)
    change Tendsto (fun ε : ℝ => A * etaScaleDensity N ε 1 (W t)) (𝓝[>] 0) (𝓝 (A * SNc N (W t)))
    exact (density_abel_unit_tendsto N (w := W t) (hw t) (hw' t)).const_mul A

/-- Lemma C on the open critical strip. The same Abel-regularised scale sum
has contour and Mellin limits on this line. -/
theorem KNc_quadForm_eq_mellin_left {N : ℕ} [NeZero N] {α β Ξ a : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < a) (ha' : a < 1) :
    TquadFormKernel (fun s z => KNc N s (starRingEnd ℂ z) / ((1+s)*(1+starRingEnd ℂ z))) α β h =
      (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, KscaleMellinIntegrand N Ξ α β (appendixProfileOfDensity Ψ) (onLine a t) := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let f := appendixProfileOfDensity Ψ
  let U := fun ε s z => etaScaleKernel N ε 1 s (starRingEnd ℂ z) / ((1+s)*(1+starRingEnd ℂ z))
  let W := onLine a
  let I := fun ε : ℝ => (1/(2*Real.pi) : ℝ) • ∫ t, FhMellin Ξ α β f (W t) * (N:ℂ)^(-W t) *
      etaScaleDensity N ε 1 (W t)
  have he (ε) : TquadFormKernel (etaScaleContourKernel N ε 1) α β h = -TquadFormKernel (U ε) α β h := by
    change TquadFormKernel (fun s z => etaScaleContourKernel N ε 1 s z) α β h = _
    simp only [etaScaleContourKernel, neg_div, TquadFormKernel_neg, U]
  have hc := ((etaScaleContour_quadForm_tendsto (N := N) B hα hβ hα' hβ').comp tendsto_abel_unit_pair).neg
  simp only [Function.comp_def, he, KquadFormBlockC, KkernelC, neg_div, TquadFormKernel_neg, neg_neg] at hc
  have hEq : (fun ε => TquadFormKernel (U ε) α β h) =ᶠ[𝓝[>] 0] I := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have H := etaScaleKernel_quadForm_eq_iterated B hα hβ hα' hβ' hab hN hε zero_le_one le_rfl
    have hq : (1 : ℝ)*2^(a-1) < 1 := by
      rw [one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have HS := etaScale_damped_series_eq_mellin (α := α) (β := β) hN B.nonnegXi
      (appendixProfile_of_appendixBand B) hε ha zero_le_one hq
    change TquadFormKernel (U ε) α β h = I ε
    rw [H]
    change -(singularSeries N : ℂ) * (∑' j, (etaScaleWeight 1 j : ℂ) * etaScaleInner N ε Ξ α β f j) = I ε
    rw [HS]
    simp only [I,W,etaScaleDensity, show ∀ a b c d : ℂ, a*b*(c*d) = c*(a*b*d) by intros; ring,
      integral_const_mul, Complex.real_smul, f]
    ring
  have hm := (mellin_abel_integral_limit (α := α) (β := β) hN B.nonnegXi
    (appendixProfile_of_appendixBand B) ha ha').const_smul (1/(2*Real.pi) : ℝ)
  exact tendsto_nhds_unique (hc.congr' hEq) hm

/-- The exact closed form of the unsigned continued K kernel for each band-limited input. -/
theorem KNc_quadForm_closed_form {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) :
    TquadFormKernel (fun s z => KNc N s (starRingEnd ℂ z) / ((1+s)*(1+starRingEnd ℂ z))) α β h =
      ∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) *
        (Fh Ξ α β (appendixProfileOfDensity Ψ) (((k+1)*N : ℕ) : ℝ) : ℂ) := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf := appendixProfile_of_appendixBand B
  rw [KNc_quadForm_eq_mellin_left B hα hβ hα' hβ' hab (a := 1/2) (by norm_num) (by norm_num),
    KscaleMellin_shift hN B.nonnegXi hf (a := 1/2) (b := 2) (by norm_num) (by norm_num) (by norm_num),
    KscaleMellin_right_eq_sum hN B.nonnegXi hf (by norm_num)]

end BandCollapse
