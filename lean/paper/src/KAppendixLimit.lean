/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixScale
import ContourIntegrableK
import MellinPow26

/-! # Removing the Abel parameters in the contour quadratic form -/

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace BandCollapse

/-- Approach zero Abel damping and unit dyadic weight through the regularised domain. -/
def etaScaleLimit : Filter (ℝ × ℝ) :=
  𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Icc 0 1] (0, 1)

private theorem eventually_etaScaleParams :
    ∀ᶠ p in etaScaleLimit, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  eventually_mem_nhdsWithin

/-- The damped density converges jointly to its meromorphic continuation at
each point of the open contour strip. -/
theorem etaScaleDensity_tendsto (N : ℕ) {w : ℂ} (hw : 0 < w.re) (hw' : w.re < 1) :
    Tendsto (fun p : ℝ × ℝ => etaScaleDensity N p.1 p.2 w) etaScaleLimit (𝓝 (SNc N w)) := by
  have hfst : Tendsto (fun p : ℝ × ℝ => p.1) etaScaleLimit (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_etaScaleParams.mono fun p hp => hp.1.le⟩
  have hsnd : Tendsto (fun p : ℝ × ℝ => (p.2 : ℂ)) etaScaleLimit (𝓝 (1 : ℂ)) := by
    have h : Tendsto (fun p : ℝ × ℝ => p.2) etaScaleLimit (𝓝 (1 : ℝ)) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h
    rw [Complex.ofReal_one] at hc
    exact hc
  have hq : ‖(2 : ℂ) ^ (w - 1)‖ < 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp; linarith)
  have hd : (1 : ℂ) - 1 * 2 ^ (w - 1) ≠ 0 := by
    simp only [one_mul, sub_ne_zero]
    intro he
    simp [← he] at hq
  rw [← etaScaleDensity_zero_one N hw hw']
  unfold etaScaleDensity etaScaleDensityFactor
  simp only [Complex.ofReal_one]
  exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul ((tendsto_const_nhds.sub
    (hsnd.mul tendsto_const_nhds)).inv₀ hd)).mul ((etaEps_tendsto hw).comp hfst)).mul tendsto_const_nhds)

/-- Density growth on a fixed line, uniformly up to both damping endpoints. -/
theorem norm_etaScaleDensity_line_le (N : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε ρ : ℝ} {w : ℂ}, 0 ≤ ε → 0 ≤ ρ → ρ ≤ 1 → w.re = a →
      ‖etaScaleDensity N ε ρ w‖ ≤ C * (1 + ‖w‖) := by
  obtain ⟨P, hP, hPN⟩ := norm_PNprod_le N ha
  let q := (2 : ℝ) ^ (a - 1)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let E := ∑' n : ℕ, (n + 1 : ℝ) ^ (-a - 1)
  have hE : 0 ≤ E := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  refine ⟨‖(singularSeries N : ℂ)‖ * q * (1-q)⁻¹ * E * P, by positivity, ?_⟩
  intro ε ρ w hε hρ hρ' hw
  let Q := (2 : ℂ) ^ (w - 1)
  have hQ : ‖Q‖ = q := by
    simp only [Q, q, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.sub_re, Complex.one_re, hw]
  have hD : 1 - q ≤ ‖1 - (ρ : ℂ) * Q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Q)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ, hQ] at h
    linarith [mul_le_of_le_one_left hq hρ']
  have hInv := inv_anti₀ (sub_pos.mpr hq') hD
  unfold etaScaleDensity etaScaleDensityFactor
  change ‖-(singularSeries N : ℂ) * (Q * (1 - (ρ : ℂ) * Q)⁻¹ * etaEps ε w * PNprod N w)‖ ≤ _
  simp only [norm_mul, norm_neg, norm_inv, hQ]
  calc
    _ ≤ ‖(singularSeries N : ℂ)‖ * (q * (1-q)⁻¹ * ((1 + ‖w‖) * E) * P) := by
      gcongr
      · exact norm_etaEps_le ha hw.ge hε
      · exact hPN w hw.ge
    _ = _ := by ring

/-- The signed, Hardy-weighted regularisation of the continued K block. -/
def etaScaleContourKernel (N : ℕ) (ε ρ : ℝ) (s z : ℂ) : ℂ :=
  -etaScaleKernel N ε ρ s (starRingEnd ℂ z) / ((1 + s) * (1 + starRingEnd ℂ z))

private theorem contourKernel_tendsto (N : ℕ) {s z : ℂ}
    (hw : 0 < (s + starRingEnd ℂ z).re) (hw' : (s + starRingEnd ℂ z).re < 1) :
    Tendsto (fun p : ℝ × ℝ => etaScaleContourKernel N p.1 p.2 s z) etaScaleLimit
      (𝓝 (KkernelC N s z)) := by
  unfold etaScaleContourKernel etaScaleKernel KkernelC KNc
  exact (((tendsto_const_nhds.mul (etaScaleDensity_tendsto N hw hw')).mul
    tendsto_const_nhds).neg).div_const _

private theorem norm_weighted_sum_le {s z : ℂ} (hs : 0 ≤ s.re) (hz : 0 ≤ z.re) :
    1 + ‖s + z‖ ≤ 5 * (‖1 + s‖ * ‖1 + z‖) := by
  have h (w : ℂ) (hw : 0 ≤ w.re) : 1 ≤ ‖1 + w‖ := by
    have := Complex.re_le_norm (1 + w)
    simp only [Complex.add_re, Complex.one_re] at this
    linarith
  have hS := h s hs
  have hZ := h z hz
  have hsz : ‖s + z‖ ≤ ‖1 + s‖ + ‖1 + z‖ + 2 := calc
    _ = ‖((1 + s) + (1 + z)) - 2‖ := by congr 1; ring
    _ ≤ ‖(1 + s) + (1 + z)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_add_le (1+s) (1+z)]
  have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ ‖1+s‖) hZ
  have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ ‖1+z‖) hS
  linarith

theorem norm_etaScaleContourKernel_uniform {N : ℕ} [NeZero N] {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hσ' : σ < 1 / 2) (hτ' : τ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε ρ : ℝ}, 0 ≤ ε → 0 ≤ ρ → ρ ≤ 1 → ∀ t u : ℝ,
      ‖etaScaleContourKernel N ε ρ (onLine σ t) (onLine τ u)‖ ≤ C := by
  obtain ⟨D, hD, hden⟩ := norm_etaScaleDensity_line_le N (a := σ + τ) (by linarith) (by linarith)
  obtain ⟨G, hG, hgamma⟩ := norm_KminusG_uniform_two hσ hτ hσ' hτ'
  let A := (N : ℝ) ^ (-(σ+τ))
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hA : 0 ≤ A := Real.rpow_nonneg hN.le _
  refine ⟨5 * A * D * G, by positivity, ?_⟩
  intro ε ρ hε hρ hρ' t u
  let s := onLine σ t
  let z := starRingEnd ℂ (onLine τ u)
  have hs : s.re = σ := by simp [s, onLine]
  have hz : z.re = τ := by simp [z, onLine]
  have hw : (s + z).re = σ + τ := by rw [Complex.add_re, hs, hz]
  have hn : ‖(N : ℂ) ^ (-(s+z))‖ = A := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hN,
      Complex.neg_re, hw]
  have hg : ‖KminusG s z‖ ≤ G := by simpa [s,z,onLine] using hgamma t (-u)
  have hdz : 0 < ‖1+s‖ * ‖1+z‖ := by
    have h1 := Complex.re_le_norm (1 + s)
    have h2 := Complex.re_le_norm (1 + z)
    simp only [Complex.add_re, Complex.one_re, hs, hz] at h1 h2
    exact mul_pos (by linarith) (by linarith)
  change ‖-((N : ℂ) ^ (-(s+z)) * etaScaleDensity N ε ρ (s+z) * KminusG s z) /
    ((1+s)*(1+z))‖ ≤ _
  rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, hn, div_le_iff₀ hdz]
  calc
    _ ≤ A * (D * (1+‖s+z‖)) * G := by gcongr; exact hden hε hρ hρ' hw
    _ ≤ A * (D * (5 * (‖1+s‖ * ‖1+z‖))) * G := by
      gcongr
      exact norm_weighted_sum_le (hs ▸ hσ.le) (hz ▸ hτ.le)
    _ = _ := by ring

private theorem measurable_etaScaleContourKernel {N : ℕ} [NeZero N] {σ τ ε ρ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hτ : 0 < τ) (hσ' : σ < 1/2) (hτ' : τ < 1/2) :
    Measurable fun p : ℝ × ℝ => etaScaleContourKernel N ε ρ (onLine σ p.1) (onLine τ p.2) := by
  let S := fun p : ℝ × ℝ => onLine σ p.1
  let Z := fun p : ℝ × ℝ => starRingEnd ℂ (onLine τ p.2)
  let W := S + Z
  have hS : Continuous S := by unfold S onLine; fun_prop
  have hZ : Continuous Z := Complex.continuous_conj.comp (by unfold onLine; fun_prop)
  have hW : Continuous W := hS.add hZ
  have hw (p : ℝ × ℝ) : 0 < (W p).re := by simpa [W,S,Z,onLine] using add_pos hσ hτ
  have he : Continuous (fun p => etaEps ε (W p)) := by
    exact (differentiableOn_etaEps hε).continuousOn.comp_continuous hW hw
  have hp : Continuous (fun p => PNprod N (W p)) := continuous_iff_continuousAt.mpr fun p =>
    (PNprod_differentiableAt (hw p)).continuousAt.comp hW.continuousAt
  have hpow {k : ℂ} (hk : k ≠ 0) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
      Measurable (fun p => k ^ f p) := by
    simp only [Complex.cpow_def_of_ne_zero hk]
    exact (Complex.continuous_exp.comp (continuous_const.mul hf)).measurable
  have hq := hpow (by norm_num : (2 : ℂ) ≠ 0) (hW.sub (continuous_const (y := (1 : ℂ))))
  have hN := hpow (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℂ) ≠ 0) hW.neg
  have hd : Measurable (fun p => etaScaleDensity N ε ρ (W p)) :=
    measurable_const.mul (((hq.mul (measurable_const.sub (measurable_const.mul hq)).inv).mul
      he.measurable).mul hp.measurable)
  have hg : Measurable (fun p => KminusG (S p) (Z p)) := by
    have hEq (p : ℝ × ℝ) : KminusG (S p) (Z p) = Kminus (S p) (Z p) :=
      KminusG_eq_Kminus (by simpa [S,onLine] using hσ) (by simpa [Z,onLine] using hτ)
        (by simpa [S,onLine] using hσ') (by simpa [Z,onLine] using hτ')
    simp_rw [hEq]
    exact ((measurable_beta_both (measurable_const.sub hS.measurable) hW.measurable).add
      (measurable_beta_both (measurable_const.sub hZ.measurable) hW.measurable)).sub
      (measurable_beta_both (measurable_const.sub hS.measurable) (measurable_const.sub hZ.measurable))
  exact ((hN.mul hd).mul hg).neg.div ((measurable_const.add hS.measurable).mul
    (measurable_const.add hZ.measurable))

private def etaScaleRow (N : ℕ) (σ τ : ℝ) (g : ℝ → ℂ) (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, etaScaleContourKernel N p.1 p.2 (onLine σ t) (onLine τ u) * g u

private instance : etaScaleLimit.IsCountablyGenerated := by unfold etaScaleLimit; infer_instance

private theorem etaScaleRow_limit {N : ℕ} [NeZero N] {σ τ : ℝ} {g : ℝ → ℂ}
    {L : Filter (ℝ × ℝ)} [L.IsCountablyGenerated] {U : ℂ → ℂ → ℂ}
    (hparams : ∀ᶠ p in L, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hkernel : ∀ {s z : ℂ}, 0 < (s + starRingEnd ℂ z).re → (s + starRingEnd ℂ z).re < 1 →
      Tendsto (fun p : ℝ × ℝ => etaScaleContourKernel N p.1 p.2 s z) L (𝓝 (U s z)))
    (hσ : 0 < σ) (hτ : 0 < τ) (hσ' : σ < 1/2) (hτ' : τ < 1/2)
    (hgm : Measurable g) (hg : Integrable g) :
    (∃ C : ℝ, ∀ᶠ p in L, Measurable (etaScaleRow N σ τ g p) ∧
      ∀ t, ‖etaScaleRow N σ τ g p t‖ ≤ C) ∧
    ∀ t : ℝ, Tendsto (fun p => etaScaleRow N σ τ g p t) L
      (𝓝 (∫ u : ℝ, U (onLine σ t) (onLine τ u) * g u)) := by
  obtain ⟨C, hC, hb⟩ := norm_etaScaleContourKernel_uniform (N := N) hσ hτ hσ' hτ'
  let F := fun (p : ℝ × ℝ) (x : ℝ × ℝ) =>
    etaScaleContourKernel N p.1 p.2 (onLine σ x.1) (onLine τ x.2) * g x.2
  have hF : ∀ᶠ p in L, Measurable (F p) ∧ ∀ x, ‖F p x‖ ≤ C * ‖g x.2‖ := by
    filter_upwards [hparams] with p hp
    refine ⟨(measurable_etaScaleContourKernel hp.1.le hσ hτ hσ' hτ').mul (hgm.comp measurable_snd), ?_⟩
    intro x
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb hp.1.le hp.2.1 hp.2.2 _ _) (norm_nonneg _)
  constructor
  · refine ⟨∫ u : ℝ, C * ‖g u‖, ?_⟩
    filter_upwards [hF] with p hp
    refine ⟨hp.1.stronglyMeasurable.integral_prod_right'.measurable, fun t => ?_⟩
    have hm : AEStronglyMeasurable (fun u : ℝ => F p (t,u)) volume := (hp.1.comp (measurable_const.prodMk measurable_id) :
      Measurable fun u : ℝ => F p (t,u)).aestronglyMeasurable
    have hi : Integrable (fun u : ℝ => F p (t,u)) :=
      (hg.norm.const_mul C).mono' hm (Eventually.of_forall fun u => hp.2 (t,u))
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hi.norm (hg.norm.const_mul C) (fun u => hp.2 (t,u)))
  · intro t
    apply tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖g u‖)
    · filter_upwards [hF] with p hp
      exact (hp.1.comp (measurable_const.prodMk measurable_id) :
        Measurable fun u : ℝ => F p (t,u)).aestronglyMeasurable
    · exact hF.mono fun p hp => Eventually.of_forall fun u => hp.2 (t,u)
    · exact hg.norm.const_mul C
    · filter_upwards with u
      exact (hkernel (by simpa [onLine] using add_pos hσ hτ)
        (by simp [onLine]; linarith)).mul tendsto_const_nhds

private theorem etaScaleOuter_tendsto {N : ℕ} [NeZero N] {α β σ : ℝ} {g : ℝ → ℂ} {h : ContourFun}
    {L : Filter (ℝ × ℝ)} [L.IsCountablyGenerated] {U : ℂ → ℂ → ℂ}
    (hparams : ∀ᶠ p in L, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hkernel : ∀ {s z : ℂ}, 0 < (s + starRingEnd ℂ z).re → (s + starRingEnd ℂ z).re < 1 →
      Tendsto (fun p : ℝ × ℝ => etaScaleContourKernel N p.1 p.2 s z) L (𝓝 (U s z)))
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    (hα' : α < 1/2) (hβ' : β < 1/2) (hσ' : σ < 1/2)
    (h1m : Measurable h.1) (h2m : Measurable h.2)
    (h1 : Integrable h.1) (h2 : Integrable h.2) (hg : Integrable g) :
    Tendsto (fun p : ℝ × ℝ => ∫ t : ℝ, starRingEnd ℂ
      (TapplyKernel (etaScaleContourKernel N p.1 p.2) α β (onLine σ t) h) * g t)
      L (𝓝 (∫ t : ℝ, starRingEnd ℂ
        (TapplyKernel (U) α β (onLine σ t) h) * g t)) := by
  obtain ⟨⟨A, hA⟩, hla⟩ := etaScaleRow_limit hparams hkernel hσ hα hσ' hα' h1m h1
  obtain ⟨⟨B, hB⟩, hlb⟩ := etaScaleRow_limit hparams hkernel hσ hβ hσ' hβ' h2m h2
  apply tendsto_integral_filter_of_dominated_convergence (fun t => (A+B) * ‖g t‖)
  · filter_upwards [hA,hB] with p ha hb
    exact (Complex.continuous_conj.measurable.comp
      (ha.1.add hb.1)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [hA,hB] with p ha hb
    filter_upwards with t
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (ha.2 t) (hb.2 t))) (norm_nonneg _)
  · exact hg.norm.const_mul _
  · filter_upwards with t
    exact (Complex.continuous_conj.continuousAt.tendsto.comp ((hla t).add (hlb t))).mul tendsto_const_nhds

private theorem etaScaleContour_quadForm_tendsto_of_kernel {N : ℕ} [NeZero N] {α β : ℝ}
    {h : ContourFun} (hm1 : Measurable h.1) (hm2 : Measurable h.2) (h1 : Integrable h.1) (h2 : Integrable h.2)
    {L : Filter (ℝ × ℝ)} [L.IsCountablyGenerated] {U : ℂ → ℂ → ℂ}
    (hparams : ∀ᶠ p in L, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hkernel : ∀ {s z : ℂ}, 0 < (s + starRingEnd ℂ z).re → (s + starRingEnd ℂ z).re < 1 →
      Tendsto (fun p : ℝ × ℝ => etaScaleContourKernel N p.1 p.2 s z) L (𝓝 (U s z)))
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    Tendsto (fun p : ℝ × ℝ => TquadFormKernel (etaScaleContourKernel N p.1 p.2) α β h)
      L (𝓝 (TquadFormKernel U α β h)) := by
  exact (etaScaleOuter_tendsto hparams hkernel hα hβ hα hα' hβ' hα' hm1 hm2 h1 h2 h1).add
    (etaScaleOuter_tendsto hparams hkernel hα hβ hβ hα' hβ' hβ' hm1 hm2 h1 h2 h2)

/-- Removing the two Abel parameters inside the contour quadratic form recovers
the continued K block. The parameters may tend to their endpoints jointly. -/
theorem etaScaleContour_quadForm_tendsto_of_lines {N : ℕ} [NeZero N] {α β : ℝ}
    {h : ContourFun} (hm1 : Measurable h.1) (hm2 : Measurable h.2) (h1 : Integrable h.1) (h2 : Integrable h.2)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    Tendsto (fun p : ℝ × ℝ => TquadFormKernel (etaScaleContourKernel N p.1 p.2) α β h)
      etaScaleLimit (𝓝 (KquadFormBlockC N α β h)) :=
  etaScaleContour_quadForm_tendsto_of_kernel hm1 hm2 h1 h2 eventually_etaScaleParams
    (contourKernel_tendsto N) hα hβ hα' hβ'

/-- Removing the two Abel parameters inside the contour quadratic form recovers
the continued K block. The parameters may tend to their endpoints jointly. -/
theorem etaScaleContour_quadForm_tendsto {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    Tendsto (fun p : ℝ × ℝ => TquadFormKernel (etaScaleContourKernel N p.1 p.2) α β h)
      etaScaleLimit (𝓝 (KquadFormBlockC N α β h)) :=
  etaScaleContour_quadForm_tendsto_of_lines (appendixBand_continuous_line1 B).measurable
    (appendixBand_continuous_line2 B).measurable (B.lineα ▸ holBand_integrable_line B.compact B.smooth α)
    (B.lineβ ▸ holBand_integrable_line B.compact B.smooth β) hα hβ hα' hβ'

/-- At fixed dyadic damping the contour quadratic form has its zero-Abel limit. -/
theorem etaScaleContour_quadForm_abel_limit {N : ℕ} [NeZero N] {α β Ξ ρ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    Tendsto (fun ε => TquadFormKernel (etaScaleContourKernel N ε ρ) α β h) (𝓝[>] 0)
      (𝓝 (TquadFormKernel (etaScaleContourKernel N 0 ρ) α β h)) := by
  let L := Filter.map (fun ε : ℝ => (ε,ρ)) (𝓝[>] 0)
  have hp : ∀ᶠ p in L, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    change ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 0 ≤ ρ ∧ ρ ≤ 1
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨hε, hρ, hρ'⟩
  let : L.IsCountablyGenerated := by unfold L; infer_instance
  refine Filter.tendsto_map'_iff.mp (etaScaleContour_quadForm_tendsto_of_kernel
    (N := N) (U := etaScaleContourKernel N 0 ρ) (appendixBand_continuous_line1 B).measurable
    (appendixBand_continuous_line2 B).measurable (B.lineα ▸ holBand_integrable_line B.compact B.smooth α)
    (B.lineβ ▸ holBand_integrable_line B.compact B.smooth β) hp ?_ hα hβ hα' hβ')
  intro s z hw _
  rw [Filter.tendsto_map'_iff]
  simp only [Function.comp_def]
  let w := s + starRingEnd ℂ z
  have he := (etaEps_tendsto (w := w) hw).mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  unfold etaScaleContourKernel etaScaleKernel etaScaleDensity etaScaleDensityFactor
  exact (((tendsto_const_nhds.mul (tendsto_const_nhds.mul ((tendsto_const_nhds.mul he).mul
    tendsto_const_nhds))).mul tendsto_const_nhds).neg).div_const _

end BandCollapse
