import ContourPIdent
import ContourPBlock
import ContourKernelBlocks

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The P-block Fubini identification on the band-limited class

This file removes the explicit integrability hypotheses of
ContourPIdent.TquadFormKernel_Pkernel_eq_PquadForm by deriving them from the
band-limited class BandContour:

* integrable_gchi_mul_conj_line (and its two line instances
  integrable_gchi_mul_conj_line_alpha / integrable_gchi_mul_conj_line_beta)
  proves that t |-> gchi N chi (line sigma t) * conj (g_sigma t) / (1 + line sigma t)
  is integrable, using the quadratic decay B.decay2, the growth estimate hgrowth,
  and the bound ||1 + line sigma t|| >= 1;
* TquadFormKernel_Pkernel_eq_PquadForm_of_band is the band version of the Fubini
  identification, with the reality hypothesis on h that the earlier file needed.

The integrability argument: with u = 1 + |t| and
L t = log (N (|t|+2)) (1 + log (|t|+2)), the growth estimate and B.decay2 give
||...|| <= C_I C_h2 L t / u^2, and Real.log_le_rpow_div with exponent 1/4 gives
L t <= 72 N^{1/4} u^{1/2}; hence the integrand is dominated by
C (1 + |t|)^{-3/2}, which is integrable by integrable_one_add_norm.
-/

noncomputable section
open MeasureTheory
open scoped Topology BigOperators

namespace BandCollapse

/-- The growth factor log (N (|t|+2)) * (1 + log (|t|+2)) of the estimate (3.9). -/
noncomputable def gchiGrowth (N : ℕ) (t : ℝ) : ℝ :=
  Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))

/-- The growth factor of (3.9) is nonnegative. -/
lemma gchiGrowth_nonneg {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : 0 ≤ gchiGrowth N t := by
  unfold gchiGrowth
  have hT1 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNT1 : (1 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by nlinarith
  have h1 : 0 ≤ Real.log ((N : ℝ) * (|t| + 2)) := Real.log_nonneg hNT1
  have h2 : 0 ≤ 1 + Real.log (|t| + 2) := by
    have := Real.log_nonneg hT1
    linarith
  exact mul_nonneg h1 h2

/-- Quantitative bound on the growth factor: log (N(|t|+2)) (1 + log(|t|+2)) is
O((1+|t|)^{1/2}), with the explicit constant 72 N^{1/4}. -/
lemma gchiGrowth_le_sqrt {N : ℕ} (t : ℝ) :
    gchiGrowth N t
      ≤ (72 * (N : ℝ) ^ (1 / 4 : ℝ)) * (1 + |t|) ^ (1 / 2 : ℝ) := by
  unfold gchiGrowth
  set u : ℝ := 1 + |t| with hu_def
  set T : ℝ := |t| + 2 with hT_def
  have hu0 : (0 : ℝ) < u := by
    rw [hu_def]; positivity
  have hu1 : (1 : ℝ) ≤ u := by
    rw [hu_def]; linarith [abs_nonneg t]
  have hT0 : (0 : ℝ) ≤ T := by
    rw [hT_def]; positivity
  have hT1 : (1 : ℝ) ≤ T := by
    rw [hT_def]; linarith [abs_nonneg t]
  have hT_le : T ≤ 2 * u := by
    rw [hT_def, hu_def]
    nlinarith [abs_nonneg t]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hNT0 : (0 : ℝ) ≤ (N : ℝ) * T := by positivity
  have hlogNT1 : Real.log ((N : ℝ) * T) ≤ ((N : ℝ) * T) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hNT0 (by norm_num)
  have hmulrpow : ((N : ℝ) * T) ^ (1 / 4 : ℝ)
      = (N : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
    Real.mul_rpow hN0 hT0
  have hT4le : T ^ (1 / 4 : ℝ) ≤ 2 * u ^ (1 / 4 : ℝ) := by
    have h1 : T ^ (1 / 4 : ℝ) ≤ (2 * u) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hT0 hT_le (by norm_num)
    have h2 : (2 * u) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (by norm_num) (le_of_lt hu0)
    have h3 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      simpa using h
    have h4 : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hu0) _
    calc T ^ (1 / 4 : ℝ) ≤ (2 * u) ^ (1 / 4 : ℝ) := h1
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := h2
      _ ≤ 2 * u ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h3 h4
  have hlogNT : Real.log ((N : ℝ) * T)
      ≤ 8 * (N : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
    calc Real.log ((N : ℝ) * T) ≤ ((N : ℝ) * T) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := hlogNT1
      _ = 4 * ((N : ℝ) * T) ^ (1 / 4 : ℝ) := by
          rw [div_eq_mul_inv, show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num, mul_comm]
      _ = 4 * ((N : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by rw [hmulrpow]
      _ = 4 * (N : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by ring
      _ ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * u ^ (1 / 4 : ℝ)) := by
          gcongr
      _ = 8 * (N : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by ring
  have hlogT1 : Real.log T ≤ T ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hT0 (by norm_num)
  have hlogT : Real.log T ≤ 8 * u ^ (1 / 4 : ℝ) := by
    calc Real.log T ≤ T ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := hlogT1
      _ = 4 * T ^ (1 / 4 : ℝ) := by
          rw [div_eq_mul_inv, show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num, mul_comm]
      _ ≤ 4 * (2 * u ^ (1 / 4 : ℝ)) := by gcongr
      _ = 8 * u ^ (1 / 4 : ℝ) := by ring
  have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hu4_nn : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hu0) _
  have hu4_ge1 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hN4_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0 _
  have hone : 1 + Real.log T ≤ 9 * u ^ (1 / 4 : ℝ) := by nlinarith
  have hprod : Real.log ((N : ℝ) * T) * (1 + Real.log T)
      ≤ (8 * (N : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * (9 * u ^ (1 / 4 : ℝ)) := by
    refine mul_le_mul hlogNT hone (by linarith) ?_
    exact mul_nonneg (mul_nonneg (by norm_num) hN4_nn) hu4_nn
  have hbb : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hu0]
    norm_num
  calc Real.log ((N : ℝ) * T) * (1 + Real.log T)
      ≤ (8 * (N : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * (9 * u ^ (1 / 4 : ℝ)) := hprod
    _ = 72 * (N : ℝ) ^ (1 / 4 : ℝ) * (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
    _ = 72 * (N : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 2 : ℝ) := by rw [hbb]

/-- Integrability of the g_chi-weighted contour integrand on one line.  With
quadratic decay of g, the growth estimate (3.9) for gchi, and 0 < sigma <= c, the
function t |-> gchi N chi (sigma+it) * conj (g t) / (1 + sigma + it) is integrable. -/
lemma integrable_gchi_mul_conj_line {N : ℕ} [NeZero N]
    {α β c C_I C_h2 : ℝ}
    (hN : 1 ≤ N) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    {σ : ℝ} (hσ0 : 0 < σ) (hσmin : min α β ≤ σ) (hσc : σ ≤ c)
    {g : ℝ → ℂ} (hcont : Continuous g)
    (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C_h2 / (1 + |t|) ^ 2)
    (χ : DirichletCharacter ℂ N) :
    Integrable (fun t : ℝ => gchi N χ (onLine σ t) * starRingEnd ℂ (g t)
      / (1 + onLine σ t)) := by
  classical
  have hline : Continuous fun t : ℝ => onLine σ t := by
    unfold onLine
    fun_prop
  have hmaps : ∀ t : ℝ, onLine σ t ∈ {w : ℂ | 0 < w.re} := by
    intro t
    simpa [onLine] using hσ0
  have hcont_gchi : Continuous fun t : ℝ => gchi N χ (onLine σ t) :=
    (hgchi_hol χ).continuousOn.comp_continuous hline hmaps
  have hcont_conj : Continuous fun t : ℝ => starRingEnd ℂ (g t) :=
    Complex.continuous_conj.comp hcont
  have hden : ∀ t : ℝ, (1 : ℂ) + onLine σ t ≠ 0 := by
    intro t hzero
    have hre := congrArg Complex.re hzero
    simp [onLine] at hre
    linarith
  have hcontF : Continuous fun t : ℝ =>
      gchi N χ (onLine σ t) * starRingEnd ℂ (g t) / (1 + onLine σ t) :=
    (hcont_gchi.mul hcont_conj).div (continuous_const.add hline) hden
  set C : ℝ := C_I * C_h2 * (72 * (N : ℝ) ^ (1 / 4 : ℝ)) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    exact mul_nonneg (mul_nonneg hCI hC2)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
  have hmaj : Integrable fun t : ℝ => C * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
    have hfr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < (3 / 2 : ℝ) := by
      rw [Module.finrank_self]
      norm_num
    have hbase : Integrable fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) :=
      integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3 / 2 : ℝ)) hfr
    exact hbase.const_mul C
  refine Integrable.mono' hmaj (hcontF.measurable.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_div, norm_mul, RCLike.norm_conj]
  have hg : ‖gchi N χ (onLine σ t)‖ ≤ C_I * gchiGrowth N t := by
    have h := hgrowth χ σ ⟨hσmin, hσc⟩ t
    simpa [gchiGrowth, onLine, mul_assoc] using h
  have hdec : ‖g t‖ ≤ C_h2 / (1 + |t|) ^ 2 := hdecay t
  have hden_ge : (1 : ℝ) ≤ ‖(1 : ℂ) + onLine σ t‖ := by
    have hre : ((1 : ℂ) + onLine σ t).re = 1 + σ := by simp [onLine]
    have h1 : |((1 : ℂ) + onLine σ t).re| ≤ ‖(1 : ℂ) + onLine σ t‖ :=
      Complex.abs_re_le_norm _
    rw [hre] at h1
    have h2 : (1 : ℝ) ≤ |1 + σ| := by
      rw [abs_of_pos (by linarith)]
      linarith
    linarith
  have hL_nn : 0 ≤ gchiGrowth N t := gchiGrowth_nonneg hN t
  have hCI_L_nn : 0 ≤ C_I * gchiGrowth N t := mul_nonneg hCI hL_nn
  have hdec_nn : 0 ≤ C_h2 / (1 + |t|) ^ 2 := div_nonneg hC2 (by positivity)
  have hstep1 : ‖gchi N χ (onLine σ t)‖ * ‖g t‖ / ‖(1 : ℂ) + onLine σ t‖
      ≤ (C_I * gchiGrowth N t) * (C_h2 / (1 + |t|) ^ 2) := by
    have h0 : ‖gchi N χ (onLine σ t)‖ * ‖g t‖ / ‖(1 : ℂ) + onLine σ t‖
        ≤ ‖gchi N χ (onLine σ t)‖ * ‖g t‖ := by
      have hnn : (0 : ℝ) ≤ ‖gchi N χ (onLine σ t)‖ * ‖g t‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simpa using div_le_self hnn hden_ge
    have h1 : ‖gchi N χ (onLine σ t)‖ * ‖g t‖
        ≤ (C_I * gchiGrowth N t) * (C_h2 / (1 + |t|) ^ 2) :=
      mul_le_mul hg hdec (norm_nonneg _) hCI_L_nn
    exact h0.trans h1
  have hlog : gchiGrowth N t
      ≤ (72 * (N : ℝ) ^ (1 / 4 : ℝ)) * (1 + |t|) ^ (1 / 2 : ℝ) :=
    gchiGrowth_le_sqrt t
  have hu0 : (0 : ℝ) < 1 + |t| := by positivity
  have hpow : (1 + |t|) ^ (1 / 2 : ℝ) * (((1 + |t|) ^ 2)⁻¹)
      = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    have hsq : ((1 + |t|) ^ 2 : ℝ) = (1 + |t|) ^ (2 : ℝ) := (Real.rpow_natCast (1 + |t|) 2).symm
    rw [hsq, ← Real.rpow_neg (le_of_lt hu0), ← Real.rpow_add hu0]
    norm_num
  have hstep2 : (C_I * gchiGrowth N t) * (C_h2 / (1 + |t|) ^ 2)
      ≤ C * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
    have h1 : gchiGrowth N t * (((1 + |t|) ^ 2)⁻¹)
        ≤ (72 * (N : ℝ) ^ (1 / 4 : ℝ)) * (1 + |t|) ^ (1 / 2 : ℝ)
            * (((1 + |t|) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    calc (C_I * gchiGrowth N t) * (C_h2 / (1 + |t|) ^ 2)
        = (C_I * C_h2) * (gchiGrowth N t * (((1 + |t|) ^ 2)⁻¹)) := by ring
      _ ≤ (C_I * C_h2) * ((72 * (N : ℝ) ^ (1 / 4 : ℝ)) * (1 + |t|) ^ (1 / 2 : ℝ)
            * (((1 + |t|) ^ 2)⁻¹)) := by
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hCI hC2)
      _ = (C_I * C_h2 * (72 * (N : ℝ) ^ (1 / 4 : ℝ)))
            * ((1 + |t|) ^ (1 / 2 : ℝ) * (((1 + |t|) ^ 2)⁻¹)) := by ring
      _ = (C_I * C_h2 * (72 * (N : ℝ) ^ (1 / 4 : ℝ)))
            * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      _ = C * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
          rw [hC_def, Real.norm_eq_abs]
  exact hstep1.trans hstep2

/-- Integrability of the alpha-line integrand. -/
lemma integrable_gchi_mul_conj_line_alpha {N : ℕ} [NeZero N]
    {M : ℕ} {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hN : 1 ≤ N) (hα : 0 < α) (hαc : α ≤ c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (χ : DirichletCharacter ℂ N) :
    Integrable (fun t : ℝ => gchi N χ (onLine α t) * starRingEnd ℂ (h.1 t)
      / (1 + onLine α t)) :=
  integrable_gchi_mul_conj_line (β := β) (c := c) hN hCI hC2 hgchi_hol hgrowth hα
    (min_le_left α β) hαc
    (bandContour_continuous_line1 B) (bandContour_decay_line1 B hαc) χ

/-- Integrability of the beta-line integrand. -/
lemma integrable_gchi_mul_conj_line_beta {N : ℕ} [NeZero N]
    {M : ℕ} {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβc : β ≤ c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (χ : DirichletCharacter ℂ N) :
    Integrable (fun t : ℝ => gchi N χ (onLine β t) * starRingEnd ℂ (h.2 t)
      / (1 + onLine β t)) :=
  integrable_gchi_mul_conj_line (β := β) (c := c) hN hCI hC2 hgchi_hol hgrowth hβ
    (min_le_right α β) hβc
    (bandContour_continuous_line2 B) (bandContour_decay_line2 B hβc) χ

/-- The P-block Fubini identification on the band-limited class. -/
theorem TquadFormKernel_Pkernel_eq_PquadForm_of_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hN : 1 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hreal : ∀ t : ℝ, starRingEnd ℂ (h.1 t) = h.1 t ∧ starRingEnd ℂ (h.2 t) = h.2 t) :
    TquadFormKernel (fun s z => Pkernel N s z) α β h = PquadForm N α β h :=
  TquadFormKernel_Pkernel_eq_PquadForm B hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth
    (fun χ => integrable_gchi_mul_conj_line_alpha B hN hα hαc hCI hC2 hgchi_hol hgrowth χ)
    (fun χ => integrable_gchi_mul_conj_line_beta B hN hβ hβc hCI hC2 hgchi_hol hgrowth χ)
    hreal

end BandCollapse

end
