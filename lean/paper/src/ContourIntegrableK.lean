import KAppendix
import H0Seven12Full
import ContourIntegrable

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory
open scoped BigOperators Topology

namespace BandCollapse

/-! ## A uniform bound for the continued K-block kernel -/

theorem norm_Kminus_uniform_two {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ‖Kminus (onLine α t) (onLine β u)‖ ≤ C := by
  let B1 : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - α - 1) * (1 - x) ^ ((α + β) - 1)
  let B2 : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - β - 1) * (1 - x) ^ ((α + β) - 1)
  let B3 : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - α - 1) * (1 - x) ^ (1 / 2 - β - 1)
  refine ⟨max (B1 + B2 + B3) 0, le_max_right _ _, fun t u => ?_⟩
  have h1 : ((1 / 2 : ℂ) - onLine α t).re = 1 / 2 - α := by simp [onLine]
  have h2 : ((1 / 2 : ℂ) - onLine β u).re = 1 / 2 - β := by simp [onLine]
  have h3 : (onLine α t + onLine β u).re = α + β := by simp [onLine]
  have hp1 : 0 < ((1 / 2 : ℂ) - onLine α t).re := by rw [h1]; linarith
  have hp2 : 0 < ((1 / 2 : ℂ) - onLine β u).re := by rw [h2]; linarith
  have hp3 : 0 < (onLine α t + onLine β u).re := by rw [h3]; linarith
  have b1 := norm_Beta_le (s := (1 / 2 : ℂ) - onLine α t) (t := onLine α t + onLine β u) hp1 hp3
  have b2 := norm_Beta_le (s := (1 / 2 : ℂ) - onLine β u) (t := onLine α t + onLine β u) hp2 hp3
  have b3 := norm_Beta_le (s := (1 / 2 : ℂ) - onLine α t) (t := (1 / 2 : ℂ) - onLine β u) hp1 hp2
  rw [h1, h3] at b1
  rw [h2, h3] at b2
  rw [h1, h2] at b3
  unfold Kminus
  have ht1 := norm_sub_le
    (Beta (1 / 2 - onLine α t) (onLine α t + onLine β u) +
      Beta (1 / 2 - onLine β u) (onLine α t + onLine β u))
    (Beta (1 / 2 - onLine α t) (1 / 2 - onLine β u))
  have ht2 := norm_add_le
    (Beta (1 / 2 - onLine α t) (onLine α t + onLine β u))
    (Beta (1 / 2 - onLine β u) (onLine α t + onLine β u))
  exact le_trans (by linarith [ht1, ht2, b1, b2, b3]) (le_max_left _ _)

theorem norm_KminusG_uniform_two {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ‖KminusG (onLine α t) (onLine β u)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := norm_Kminus_uniform_two hα0 hβ0 hα2 hβ2
  refine ⟨C, hC, fun t u => ?_⟩
  rw [KminusG_eq_Kminus]
  · exact hbound t u
  · simpa [onLine] using hα0
  · simpa [onLine] using hβ0
  · simpa [onLine] using hα2
  · simpa [onLine] using hβ2

theorem norm_SNc_analytic_line_le (N : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖SNc N ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C * (1 + |v|) := by
  obtain ⟨C, hC, hbound⟩ := norm_SN_analytic_line_le N ha0 ha1
  exact ⟨C, hC, fun v => by simpa [SNc] using hbound v⟩

theorem one_add_abs_le_two_norm_one_add_onLine {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    1 + |t| ≤ 2 * ‖(1 : ℂ) + onLine σ t‖ := by
  have hre : ((1 : ℂ) + onLine σ t).re = 1 + σ := by simp [onLine]
  have him : ((1 : ℂ) + onLine σ t).im = t := by simp [onLine]
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + onLine σ t‖ := by
    have h := Complex.abs_re_le_norm ((1 : ℂ) + onLine σ t)
    rw [hre] at h
    have hpos : (0 : ℝ) < 1 + σ := by linarith
    rw [abs_of_pos hpos] at h
    linarith
  have h2 : |t| ≤ ‖(1 : ℂ) + onLine σ t‖ := by
    have h := Complex.abs_im_le_norm ((1 : ℂ) + onLine σ t)
    simpa [him] using h
  have hmax : (1 + |t|) / 2 ≤ max (1 : ℝ) |t| := by
    rcases le_total (1 : ℝ) |t| with h | h
    · rw [max_eq_right h]; nlinarith [abs_nonneg t]
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have hge : max (1 : ℝ) |t| ≤ ‖(1 : ℂ) + onLine σ t‖ := max_le h1 h2
  linarith

theorem norm_KkernelC_uniform {N : ℕ} [NeZero N] {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ‖KkernelC N (onLine α t) (onLine β u)‖ ≤ C := by
  obtain ⟨CK, hCK, hK⟩ := norm_KminusG_uniform_two hα0 hβ0 hα2 hβ2
  obtain ⟨CS, hCS, hS⟩ := norm_SNc_analytic_line_le N (a := α + β) (by linarith) (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let Cn : ℝ := (N : ℝ) ^ (-(α + β))
  refine ⟨4 * Cn * CS * CK, by positivity, fun t u => ?_⟩
  set s := onLine α t
  set z := onLine β u
  set w := s + starRingEnd ℂ z
  have hwre : w.re = α + β := by simp [w, s, z, onLine]
  have hwim : w.im = t - u := by simp [w, s, z, onLine]; ring
  have hw : w = ((α + β : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hwre, hwim]
  have hNnorm : ‖(N : ℂ) ^ (-w)‖ = Cn := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_num]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos (-w)]
    simp [Cn, hwre]
  have hSN : ‖SNc N w‖ ≤ CS * (1 + |t - u|) := by
    have h := hS (t - u)
    simpa [hw] using h
  have hKG : ‖KminusG s (starRingEnd ℂ z)‖ ≤ CK := by
    have h := hK t (-u)
    simpa [s, z, onLine] using h
  have hden1 : 1 + |t| ≤ 2 * ‖(1 : ℂ) + s‖ := by
    simpa [s] using one_add_abs_le_two_norm_one_add_onLine hα0 t
  have hden2 : 1 + |u| ≤ 2 * ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
    have h := one_add_abs_le_two_norm_one_add_onLine hβ0 u
    have hconj : (1 : ℂ) + starRingEnd ℂ z = starRingEnd ℂ ((1 : ℂ) + z) := by simp
    rw [hconj, RCLike.norm_conj]
    simpa [z] using h
  have hdenpos : 0 < ‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
    have h1 : (0 : ℝ) < ‖(1 : ℂ) + s‖ := by
      have hpos : (0 : ℝ) < 1 + |t| := by positivity
      linarith
    have h2 : (0 : ℝ) < ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
      have hpos : (0 : ℝ) < 1 + |u| := by positivity
      linarith
    positivity
  have hnum : ‖(N : ℂ) ^ (-w) * SNc N w * KminusG s (starRingEnd ℂ z)‖
      ≤ Cn * (CS * (1 + |t - u|)) * CK := by
    rw [norm_mul, norm_mul, hNnorm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSN (by positivity)) hKG (norm_nonneg _) (by positivity)
  have hden : ((1 + |t|) * (1 + |u|)) / 4
      ≤ ‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
    have hmul : (1 + |t|) * (1 + |u|)
        ≤ (2 * ‖(1 : ℂ) + s‖) * (2 * ‖(1 : ℂ) + starRingEnd ℂ z‖) :=
      mul_le_mul hden1 hden2 (by positivity) (by positivity)
    nlinarith
  have hineq : 1 + |t - u| ≤ (1 + |t|) * (1 + |u|) := by
    have h : |t - u| ≤ |t| + |u| := by
      calc |t - u| = |t + (-u)| := by congr 1
        _ ≤ |t| + |-u| := abs_add_le _ _
        _ = |t| + |u| := by simp
    nlinarith [abs_nonneg t, abs_nonneg u]
  have hdenlower : 1 + |t - u| ≤ 4 * (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖) := by
    calc
      1 + |t - u| ≤ (1 + |t|) * (1 + |u|) := hineq
      _ ≤ 4 * (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖) := by nlinarith
  calc
    ‖KkernelC N (onLine α t) (onLine β u)‖
        = ‖-((N : ℂ) ^ (-w) * SNc N w * KminusG s (starRingEnd ℂ z))
            / ((1 + s) * (1 + starRingEnd ℂ z))‖ := by
              simp [KkernelC, KNc, s, z, w]
    _ = ‖(N : ℂ) ^ (-w) * SNc N w * KminusG s (starRingEnd ℂ z)‖
          / ‖(1 + s) * (1 + starRingEnd ℂ z)‖ := by
      rw [neg_div, norm_neg, norm_div]
    _ ≤ (Cn * (CS * (1 + |t - u|)) * CK)
          / (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖) := by
      gcongr
      rw [norm_mul]
    _ = Cn * CS * CK * ((1 + |t - u|)
          / (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖)) := by
      field_simp [ne_of_gt hdenpos]
    _ ≤ Cn * CS * CK * 4 := by
      gcongr
      rw [div_le_iff₀ hdenpos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdenlower
    _ = 4 * Cn * CS * CK := by ring


private theorem continuousAt_Gamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ContinuousAt Complex.Gamma w := by
  apply Complex.continuousAt_Gamma
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  linarith [show 0 ≤ (m : ℝ) by positivity]

/-- The continued kernel is jointly continuous on each pair of vertical lines
inside the open Beta region. -/
theorem continuous_KkernelC_onLines {N : ℕ} [NeZero N] {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hσ₂ : σ < 1 / 2) (hτ₂ : τ < 1 / 2) :
    Continuous (fun p : ℝ × ℝ => KkernelC N (onLine σ p.1) (onLine τ p.2)) := by
  let S := fun p : ℝ × ℝ => onLine σ p.1
  let Z := fun p : ℝ × ℝ => starRingEnd ℂ (onLine τ p.2)
  let W := S + Z
  have hS : Continuous S := by unfold S onLine; fun_prop
  have hZ : Continuous Z := by
    exact Complex.continuous_conj.comp (by unfold onLine; fun_prop)
  have hW : Continuous W := hS.add hZ
  rw [continuous_iff_continuousAt]
  intro p
  have hs : (S p).re = σ := by simp [S, onLine]
  have hz : (Z p).re = τ := by simp [Z, onLine]
  have hw : (W p).re = σ + τ := by simp [W, hs, hz]
  have hw₀ : 0 < (W p).re := by rw [hw]; linarith
  have hw₁ : W p ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    rw [hw, Complex.one_re] at hr
    linarith
  have hζ := (differentiableAt_riemannZeta hw₁).continuousAt.comp hW.continuousAt
  have hP := (PNprod_differentiableAt (N := N) hw₀).continuousAt.comp hW.continuousAt
  have hSN : ContinuousAt (fun q => SNc N (W q)) p :=
    (continuousAt_const.mul hζ).mul hP
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpow : ContinuousAt (fun q => (N : ℂ) ^ (-W q)) p := by
    simp only [Complex.cpow_def_of_ne_zero hN]
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hW.continuousAt.neg)
  have hΓ {f : ℝ × ℝ → ℂ} (hf : ContinuousAt f p) (hr : 0 < (f p).re) :
      ContinuousAt (fun q => Complex.Gamma (f q)) p :=
    (continuousAt_Gamma_of_re_pos hr).comp hf
  have hG1 := hΓ (continuousAt_const.sub hS.continuousAt)
    (show 0 < ((1 / 2 : ℂ) - S p).re by simp [hs]; linarith)
  have hG2 := hΓ (continuousAt_const.sub hZ.continuousAt)
    (show 0 < ((1 / 2 : ℂ) - Z p).re by simp [hz]; linarith)
  have hGw := hΓ hW.continuousAt hw₀
  have h₁ : 0 < ((1 / 2 : ℂ) + Z p).re := by simp [hz]; linarith
  have h₂ : 0 < ((1 / 2 : ℂ) + S p).re := by simp [hs]; linarith
  have h₃ : 0 < ((1 : ℂ) - S p - Z p).re := by simp [hs, hz]; linarith
  have hd₁ := hΓ (continuousAt_const.add hZ.continuousAt) h₁
  have hd₂ := hΓ (continuousAt_const.add hS.continuousAt) h₂
  have hd₃ := hΓ ((continuousAt_const.sub hS.continuousAt).sub hZ.continuousAt) h₃
  have hG : ContinuousAt (fun q => KminusG (S q) (Z q)) p := by
    exact (((hG1.mul hGw).div hd₁ (Complex.Gamma_ne_zero_of_re_pos h₁)).add
      ((hG2.mul hGw).div hd₂ (Complex.Gamma_ne_zero_of_re_pos h₂))).sub
      ((hG1.mul hG2).div hd₃ (Complex.Gamma_ne_zero_of_re_pos h₃))
  have hdenS : (1 : ℂ) + S p ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [hs] at hr
    linarith
  have hdenZ : (1 : ℂ) + Z p ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [hz] at hr
    linarith
  exact ((hNpow.mul hSN).mul hG).neg.div
    ((continuousAt_const.add hS.continuousAt).mul (continuousAt_const.add hZ.continuousAt))
    (mul_ne_zero hdenS hdenZ)

private theorem integrable_bounded_kernel_pair {F : ℝ × ℝ → ℂ} {g j : ℝ → ℂ} {C : ℝ}
    (hF : Measurable F) (hC : ∀ p, ‖F p‖ ≤ C)
    (hg : Integrable g) (hj : Integrable j) (hjm : Measurable j) :
    (∀ t : ℝ, Integrable (fun u : ℝ => F (t, u) * j u)) ∧
      Integrable (fun t : ℝ => starRingEnd ℂ (∫ u : ℝ, F (t, u) * j u) * g t) := by
  have hpair : Measurable (fun p : ℝ × ℝ => F p * j p.2) := hF.mul (hjm.comp measurable_snd)
  have hbound (t u : ℝ) : ‖F (t, u) * j u‖ ≤ C * ‖j u‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (t, u)) (norm_nonneg _)
  have hi (t : ℝ) : Integrable (fun u : ℝ => F (t, u) * j u) := by
    refine (hj.norm.const_mul C).mono'
      (hpair.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (hbound t)
  refine ⟨hi, ?_⟩
  have hmeas : StronglyMeasurable (fun t : ℝ => ∫ u : ℝ, F (t, u) * j u) :=
    hpair.stronglyMeasurable.integral_prod_right'
  have houter : AEStronglyMeasurable
      (fun t : ℝ => starRingEnd ℂ (∫ u : ℝ, F (t, u) * j u) * g t) volume :=
    (Complex.continuous_conj.measurable.comp hmeas.measurable).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  refine (hg.norm.const_mul (C * ∫ u : ℝ, ‖j u‖)).mono' houter ?_
  filter_upwards with t
  rw [norm_mul, Complex.norm_conj]
  refine mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  rw [← integral_const_mul]
  exact integral_mono (hi t).norm (hj.norm.const_mul C) (hbound t)

private theorem integrable_KkernelC_pair {N : ℕ} [NeZero N] {σ τ : ℝ} {g j : ℝ → ℂ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hσ₂ : σ < 1 / 2) (hτ₂ : τ < 1 / 2)
    (hg : Integrable g) (hj : Integrable j) (hjm : Measurable j) :
    (∀ t : ℝ, Integrable (fun u : ℝ => KkernelC N (onLine σ t) (onLine τ u) * j u)) ∧
      Integrable (fun t : ℝ => starRingEnd ℂ
        (∫ u : ℝ, KkernelC N (onLine σ t) (onLine τ u) * j u) * g t) := by
  obtain ⟨C, _, hb⟩ := norm_KkernelC_uniform (N := N) hσ hτ hσ₂ hτ₂
  exact integrable_bounded_kernel_pair (continuous_KkernelC_onLines hσ hτ hσ₂ hτ₂).measurable
    (C := C) (fun p => hb p.1 p.2) hg hj hjm

/-- The continued K block satisfies all six integrability conditions on
vertical lines in the Beta region, for measurable integrable line data. -/
theorem kernelIntegrable_KkernelC_of_integrable {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (hα : 0 < α) (hβ : 0 < β) (hα₂ : α < 1 / 2) (hβ₂ : β < 1 / 2)
    (hma : Measurable h.1) (hmb : Measurable h.2)
    (hia : Integrable h.1) (hib : Integrable h.2) :
    KernelIntegrable (KkernelC N) α β h := by
  have haa := integrable_KkernelC_pair (N := N) hα hα hα₂ hα₂ hia hia hma
  have hab := integrable_KkernelC_pair (N := N) hα hβ hα₂ hβ₂ hia hib hmb
  have hba := integrable_KkernelC_pair (N := N) hβ hα hβ₂ hα₂ hib hia hma
  have hbb := integrable_KkernelC_pair (N := N) hβ hβ hβ₂ hβ₂ hib hib hmb
  refine ⟨haa.1, hab.1, hba.1, hbb.1, ?_, ?_⟩
  · simpa only [TapplyKernel, map_add, add_mul, Pi.add_def] using haa.2.add hab.2
  · simpa only [TapplyKernel, map_add, add_mul, Pi.add_def] using hba.2.add hbb.2

/-- The continued K block is integrable for the band-limited contour data
of Corollary 3.3. -/
theorem kernelIntegrable_KkernelC {N M : ℕ} [NeZero N] {α β c C₂ C₄ K Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : BandContour M α β c C₂ C₄ K Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα₂ : α < 1 / 2) (hβ₂ : β < 1 / 2) :
    KernelIntegrable (KkernelC N) α β h := by
  have hia : Integrable h.1 := by rw [B.lineα]; exact holBand_integrable_line B.compact B.smooth α
  have hib : Integrable h.2 := by rw [B.lineβ]; exact holBand_integrable_line B.compact B.smooth β
  exact kernelIntegrable_KkernelC_of_integrable hα hβ hα₂ hβ₂
    (bandContour_continuous_line1 B).measurable (bandContour_continuous_line2 B).measurable hia hib

end BandCollapse
