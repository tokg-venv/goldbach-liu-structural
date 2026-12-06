/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendix
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Dilation derivatives of the weighted line amplitude -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace BandCollapse

/-- Amplitudes smooth at positive scales with a square-root germ at zero
and a finite upper cutoff. -/
structure ScaleAmplitude (g : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)
  nonpos : ∀ x ≤ 0, g x = 0
  upper : ∃ b : ℝ, ∀ x > b, g x = 0
  lower : ∃ a : ℝ, 0 < a ∧ ∃ C : ℂ, ∀ x < a, g x = C * (Real.sqrt x : ℂ)

/-- Infinitesimal generator of dilations on the line. -/
def scaleEuler (g : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv g x

theorem scaleAmplitude_weightedLplus {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) : ScaleAmplitude (weightedLplus Ξ α β f) := by
  refine ⟨contDiffOn_weightedLplus hΞ hf, fun _ hx => weightedLplus_eq_zero_of_nonpos hx,
    ⟨Real.exp Ξ, fun _ hx => weightedLplus_eq_zero_of_exp_le hΞ hx.le⟩, ?_⟩
  let a := Real.exp (-Ξ)
  refine ⟨a, Real.exp_pos _, (Real.sqrt (2 * Real.pi) : ℂ) * ∑ σ ∈ ({α, β} : Finset ℝ),
    ∫ ξ in (-Ξ)..(max (-Ξ) (-Real.log a)), f ξ * (Real.exp ((1 + 2 * σ) * ξ) : ℂ), ?_⟩
  intro x hx
  unfold weightedLplus
  rw [max_eq_right hx.le]
  ring

theorem continuous_scaleAmplitude {g : ℝ → ℂ} (hg : ScaleAmplitude g) : Continuous g := by
  obtain ⟨a, ha, C, hC⟩ := hg.lower
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x < a
  · have hc : Continuous (fun y : ℝ => C * (Real.sqrt y : ℂ)) := by fun_prop
    exact hc.continuousAt.congr (Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy => (hC y hy).symm)
  · exact hg.smooth.continuousOn.continuousAt (Ioi_mem_nhds (ha.trans_le (le_of_not_gt hx)))

theorem hasCompactSupport_scaleAmplitude {g : ℝ → ℂ} (hg : ScaleAmplitude g) : HasCompactSupport g := by
  obtain ⟨b, hb⟩ := hg.upper
  apply HasCompactSupport.intro (K := Set.Icc 0 b) isCompact_Icc
  intro x hx
  by_cases hx' : x ≤ 0
  · exact hg.nonpos x hx'
  · exact hb _ (lt_of_not_ge fun h => hx ⟨le_of_not_ge hx', h⟩)

theorem scaleAmplitude_euler {g : ℝ → ℂ} (hg : ScaleAmplitude g) : ScaleAmplitude (scaleEuler g) := by
  obtain ⟨a, ha, C, hC⟩ := hg.lower
  obtain ⟨b, hb⟩ := hg.upper
  have hzero {x : ℝ} (hx : x < 0) : deriv g x = 0 := by
    have he : g =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy => hg.nonpos _ (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  refine ⟨?_, ?_, ⟨b, ?_⟩, ⟨a, ha, C/2, ?_⟩⟩
  · exact Complex.ofRealCLM.contDiff.contDiffOn.mul (hg.smooth.deriv_of_isOpen isOpen_Ioi (by simp))
  · intro x hx
    rcases hx.eq_or_lt with rfl | h
    · simp [scaleEuler]
    · simp [scaleEuler, hzero h]
  · intro x hx
    have he : g =ᶠ[𝓝 x] fun _ => (0 : ℂ) := Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy => hb y hy
    simp [scaleEuler, he.deriv_eq]
  · intro x hx
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [scaleEuler, hzero h, Real.sqrt_eq_zero_of_nonpos h.le]
    · simp [scaleEuler]
    · have he : g =ᶠ[𝓝 x] fun y => C * (Real.sqrt y : ℂ) := Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy => hC y hy
      have hd := ((Real.hasDerivAt_sqrt h.ne').ofReal_comp.const_mul C).deriv
      have hsq : (Real.sqrt x : ℂ)^2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt h.le
      have hn : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
      rw [scaleEuler, he.deriv_eq, hd, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp
      linear_combination C * hsq.symm

/-- Differentiating a dilation also works for nonpositive sample points. -/
theorem hasDerivAt_scaleAmplitude_dilate {g : ℝ → ℂ} (hg : ScaleAmplitude g) (t x : ℝ) :
    HasDerivAt (fun u => g (Real.exp u * x)) (scaleEuler g (Real.exp t * x)) t := by
  by_cases hx : 0 < x
  · have hz := mul_pos (Real.exp_pos t) hx
    have hd := (hg.smooth.contDiffAt (Ioi_mem_nhds hz)).differentiableAt (by simp)
    simpa only [scaleEuler, Function.comp_def, Complex.real_smul] using
      hd.hasDerivAt.scomp t ((Real.hasDerivAt_exp t).mul_const x)
  · have he (u : ℝ) : g (Real.exp u * x) = 0 := hg.nonpos _ (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (le_of_not_gt hx))
    simp only [he, (scaleAmplitude_euler hg).nonpos _ (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (le_of_not_gt hx))]
    exact hasDerivAt_const _ _


/-- Both scale integrals arise by sampling this bilinear form at slopes 1 and -1. -/
def scalePair (g h : ℝ → ℂ) (r A : ℝ) : ℂ := ∫ x, g x * h (r*x+A)

private def dilatedPair (g h : ℝ → ℂ) (r A t x : ℝ) : ℂ :=
  g (Real.exp t * x) * h (Real.exp t * (r*x+A))

private theorem continuous_dilatedPair {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r A t : ℝ) : Continuous (dilatedPair g h r A t) := by
  unfold dilatedPair
  exact ((continuous_scaleAmplitude hg).comp (by fun_prop)).mul
    ((continuous_scaleAmplitude hh).comp (by fun_prop))

private theorem integrable_scalePair {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r A : ℝ) : Integrable (fun x => g x * h (r*x+A)) :=
  ((continuous_scaleAmplitude hg).mul ((continuous_scaleAmplitude hh).comp (by fun_prop))).integrable_of_hasCompactSupport
    (hasCompactSupport_scaleAmplitude hg).mul_right

private theorem integral_dilatedPair (g h : ℝ → ℂ) (r A t : ℝ) :
    (∫ x, dilatedPair g h r A t x) = ((Real.exp t : ℂ)⁻¹) * scalePair g h r (Real.exp t * A) := by
  have he (x : ℝ) : Real.exp t*(r*x+A) = r*(Real.exp t*x) + Real.exp t*A := by ring
  simpa only [dilatedPair, he, scalePair, abs_of_nonneg (inv_nonneg.mpr (Real.exp_pos t).le),
    Complex.real_smul, Complex.ofReal_inv] using
    Measure.integral_comp_mul_left (fun x => g x * h (r*x + Real.exp t*A)) (Real.exp t)

private theorem integral_dilatedPair_hasDerivAt {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r A : ℝ) :
    HasDerivAt (fun t => ∫ x, dilatedPair g h r A t x)
      (scalePair (scaleEuler g) h r A + scalePair g (scaleEuler h) r A) 0 := by
  let Dg := scaleEuler g
  let Dh := scaleEuler h
  have hDg := scaleAmplitude_euler hg
  have hDh := scaleAmplitude_euler hh
  let d := fun t x => dilatedPair Dg h r A t x + dilatedPair g Dh r A t x
  obtain ⟨b₁, h₁⟩ := hg.upper
  obtain ⟨b₂, h₂⟩ := hDg.upper
  let b := max (max b₁ b₂) 1
  have hb : 0 ≤ b := le_trans zero_le_one (le_max_right _ _)
  let R := b / Real.exp (-1)
  let S := Set.Icc (0:ℝ) R
  obtain ⟨G, hG⟩ := (hasCompactSupport_scaleAmplitude hg).exists_bound_of_continuous (continuous_scaleAmplitude hg)
  obtain ⟨H, hH⟩ := (hasCompactSupport_scaleAmplitude hh).exists_bound_of_continuous (continuous_scaleAmplitude hh)
  obtain ⟨G', hG'⟩ := (hasCompactSupport_scaleAmplitude hDg).exists_bound_of_continuous (continuous_scaleAmplitude hDg)
  obtain ⟨H', hH'⟩ := (hasCompactSupport_scaleAmplitude hDh).exists_bound_of_continuous (continuous_scaleAmplitude hDh)
  let B := G'*H + G*H'
  have hbound (x t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) : ‖d t x‖ ≤ S.indicator (fun _ => B) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      refine (norm_add_le _ _).trans ?_
      simp only [dilatedPair, norm_mul, B, Dg, Dh]
      exact add_le_add (mul_le_mul (hG' _) (hH _) (norm_nonneg _) ((norm_nonneg _).trans (hG' 0)))
        (mul_le_mul (hG _) (hH' _) (norm_nonneg _) ((norm_nonneg _).trans (hG 0)))
    · rw [Set.indicator_of_notMem hx]
      have hz : g (Real.exp t*x) = 0 ∧ Dg (Real.exp t*x) = 0 := by
        by_cases hx₀ : x < 0
        · have hn := (mul_neg_of_pos_of_neg (Real.exp_pos t) hx₀).le
          exact ⟨hg.nonpos _ hn, hDg.nonpos _ hn⟩
        · have hRx : R < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hx₀, h⟩
          have hb' := (div_lt_iff₀ (Real.exp_pos (-1))).mp hRx
          have hx' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.1.le) (le_of_not_gt hx₀)
          have hbx : b < Real.exp t*x := by linarith only [hb', hx', mul_comm x (Real.exp t)]
          exact ⟨h₁ _ ((le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hbx),
            h₂ _ ((le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hbx)⟩
      simp only [d, dilatedPair, hz.1, hz.2, zero_mul, add_zero, norm_zero, le_rfl]
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := dilatedPair g h r A) (F' := d) (s := Set.Ioo (-1:ℝ) 1) (x₀ := 0)
    (Ioo_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall (fun t =>
      (continuous_dilatedPair hg hh r A t).aestronglyMeasurable))
    (by change Integrable (fun x => g (Real.exp 0 * x) * h (Real.exp 0 * (r*x+A))); simpa only [Real.exp_zero, one_mul] using integrable_scalePair hg hh r A)
    (((continuous_dilatedPair hDg hh r A 0).add (continuous_dilatedPair hg hDh r A 0)).aestronglyMeasurable)
    (ae_of_all _ hbound) ((integrableOn_const (by exact measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
    (ae_of_all _ fun x t _ => (hasDerivAt_scaleAmplitude_dilate hg t x).mul
      (hasDerivAt_scaleAmplitude_dilate hh t (r*x+A)))
  simpa only [d, dilatedPair, Real.exp_zero, one_mul, integral_add
    (integrable_scalePair hDg hh r A) (integrable_scalePair hg hDh r A), scalePair, Dg, Dh] using hi.2

/-- Differentiation in log scale transfers to the two compact amplitudes. -/
theorem hasDerivAt_log_scalePair {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r t : ℝ) :
    HasDerivAt (fun u => scalePair g h r (Real.exp u))
      (scalePair g h r (Real.exp t) + scalePair (scaleEuler g) h r (Real.exp t) +
        scalePair g (scaleEuler h) r (Real.exp t)) t := by
  have H := (Real.hasDerivAt_exp (0:ℝ)).ofReal_comp.mul
    (integral_dilatedPair_hasDerivAt hg hh r (Real.exp t))
  have he (u : ℝ) : (Real.exp u : ℂ) * (∫ x, dilatedPair g h r (Real.exp t) u x) =
      scalePair g h r (Real.exp (u+t)) := by
    rw [integral_dilatedPair, Real.exp_add, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Real.exp_pos u).ne'), one_mul]
  change HasDerivAt (fun u : ℝ => (Real.exp u : ℂ) * ∫ x, dilatedPair g h r (Real.exp t) u x) _ 0 at H
  rw [funext he] at H
  simp only [Real.exp_zero, Complex.ofReal_one, one_mul, integral_dilatedPair, inv_one] at H
  have ht := H.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  simpa only [Function.comp_def, id_eq, sub_add_cancel, one_smul, add_assoc, one_mul] using ht

private theorem deriv_log_scalePair {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r : ℝ) :
    deriv (fun u => scalePair g h r (Real.exp u)) = fun u =>
      scalePair g h r (Real.exp u) + scalePair (scaleEuler g) h r (Real.exp u)
        + scalePair g (scaleEuler h) r (Real.exp u) :=
  funext fun t => (hasDerivAt_log_scalePair hg hh r t).deriv

theorem contDiff_log_scalePair {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => scalePair g h r (Real.exp t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g h with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_log_scalePair hg hh r t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_log_scalePair hg hh r t).differentiableAt, by simp, ?_⟩
    rw [deriv_log_scalePair hg hh]
    exact ((ih hg hh).add (ih (scaleAmplitude_euler hg) hh)).add (ih hg (scaleAmplitude_euler hh))

theorem bounded_iteratedDeriv_log_scalePair {g h : ℝ → ℂ} (hg : ScaleAmplitude g)
    (hh : ScaleAmplitude h) (r : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ t, ‖iteratedDeriv n (fun u => scalePair g h r (Real.exp u)) t‖ ≤ C := by
  induction n generalizing g h with
  | zero =>
    obtain ⟨C, hC⟩ := (hasCompactSupport_scaleAmplitude hh).exists_bound_of_continuous (continuous_scaleAmplitude hh)
    refine ⟨(∫ x, ‖g x‖) * C, fun t => ?_⟩
    simp only [iteratedDeriv_zero, scalePair]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    exact integral_mono ((integrable_scalePair hg hh _ _).norm)
      (((continuous_scaleAmplitude hg).integrable_of_hasCompactSupport (hasCompactSupport_scaleAmplitude hg)).norm.mul_const C)
      (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih hg hh
    obtain ⟨D, hD⟩ := ih (scaleAmplitude_euler hg) hh
    obtain ⟨E, hE⟩ := ih hg (scaleAmplitude_euler hh)
    refine ⟨C+D+E, fun t => ?_⟩
    rw [iteratedDeriv_succ', deriv_log_scalePair hg hh]
    let P := fun g h t => scalePair g h r (Real.exp t)
    have hg₀ : ContDiff ℝ n (P g h) := (contDiff_log_scalePair hg hh r).of_le (by simp)
    have hg₁ : ContDiff ℝ n (P (scaleEuler g) h) := (contDiff_log_scalePair (scaleAmplitude_euler hg) hh r).of_le (by simp)
    have hg₂ : ContDiff ℝ n (P g (scaleEuler h)) := (contDiff_log_scalePair hg (scaleAmplitude_euler hh) r).of_le (by simp)
    change ‖iteratedDeriv n ((P g h + P (scaleEuler g) h) + P g (scaleEuler h)) t‖ ≤ _
    have hadd : ContDiff ℝ n (P g h + P (scaleEuler g) h) := hg₀.add hg₁
    rw [iteratedDeriv_add hadd.contDiffAt hg₂.contDiffAt, iteratedDeriv_add hg₀.contDiffAt hg₁.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hC t) (hD t))) (hE t))

private theorem scaleAmplitude_conj {g : ℝ → ℂ} (hg : ScaleAmplitude g) :
    ScaleAmplitude (fun x => starRingEnd ℂ (g x)) := by
  obtain ⟨b, hb⟩ := hg.upper
  obtain ⟨a, ha, C, hC⟩ := hg.lower
  exact ⟨Complex.conjCLE.contDiff.comp_contDiffOn hg.smooth, fun x hx => by simp [hg.nonpos _ hx],
    ⟨b, fun x hx => by simp [hb _ hx]⟩, ⟨a, ha, starRingEnd ℂ C, fun x hx => by simp [hC _ hx]⟩⟩

/-- Uniform bounds for all dilation derivatives of the single-scale model, up to the lower endpoint. -/
theorem bounded_iteratedDeriv_log_Fh {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) (n : ℕ) :
    ∃ C : ℝ, ∀ t, ‖iteratedDeriv n (fun u => (Fh Ξ α β f (Real.exp u) : ℂ)) t‖ ≤ C := by
  let g := weightedLplus Ξ α β f
  let q := fun r t => scalePair (fun x => starRingEnd ℂ (g x)) g r (Real.exp t)
  have hg : ScaleAmplitude g := scaleAmplitude_weightedLplus hΞ hf
  have hc := scaleAmplitude_conj hg
  have hd (r : ℝ) : ContDiff ℝ n (q r) := (contDiff_log_scalePair hc hg r).of_le (by simp)
  obtain ⟨C, hC⟩ := bounded_iteratedDeriv_log_scalePair hc hg 1 n
  obtain ⟨D, hD⟩ := bounded_iteratedDeriv_log_scalePair hc hg (-1) n
  let L := Complex.ofRealCLM.comp Complex.reCLM
  let v := q 1 + q 1 - q (-1)
  have hv : ContDiff ℝ n v := ((hd 1).add (hd 1)).sub (hd (-1))
  have hv' : ContDiff ℝ n (q 1 + q 1) := (hd 1).add (hd 1)
  have he : (fun u => (Fh Ξ α β f (Real.exp u) : ℂ)) = L ∘ v := by
    funext u
    simp only [v, q, Fh, I1_eq_integral_weightedLplus (Real.exp_pos u).le,
      I3_eq_integral_weightedLplus, L, Function.comp_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.ofRealCLM_apply, Pi.sub_apply, Pi.add_apply, scalePair,
      one_mul, neg_one_mul, Complex.sub_re, Complex.add_re, g, show ∀ x y : ℝ, x-y = -y+x by intros; ring]
    push_cast
    ring
  refine ⟨‖L‖ * (C+C+D), fun t => ?_⟩
  rw [he, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hv.contDiffAt le_rfl]
  change ‖L (iteratedDeriv n v t)‖ ≤ _
  apply (L.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show v = q 1 + q 1 - q (-1) from rfl, iteratedDeriv_sub hv'.contDiffAt (hd _).contDiffAt,
    iteratedDeriv_add (hd _).contDiffAt (hd _).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hC t) (hC t))) (hD t))

end BandCollapse
