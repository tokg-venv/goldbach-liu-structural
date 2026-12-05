import ContourIntegrableD
import ContourPIdent

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open MeasureTheory
open scoped Topology BigOperators

namespace BandCollapse

attribute [local instance] Classical.propDecidable

/-!
# Integrability of the P-block kernel on the two-line contour

This file proves the Li--Liu Proposition 5.3 integrability input for the P block:
for band-limited contour data h whose two contour lines lie in the strip where all
g_chi are holomorphic, the kernel

  Pkernel N s z = PN N s z / ((1 + s)(1 + conj z)),
  PN N s z = (2/phi) sum_{chi odd} g_chi(s) conj (g_chi(z))

satisfies the six integrability conditions of KernelIntegrable.  This is the P
block analogue of ContourIntegrableD.kernelIntegrable_DkernelC.

The two halves:

* Inner integrability.  For a base point s of real part sigma1 and a line of real
  part sigma2 in [min alpha beta, c], the chi-summand of the kernel is a constant
  (in tau) times conj (g_chi) * g / (1 + conj line), whose integrability is the
  content of ContourPIdent.integrable_conj_PslotLine.  The key one-dimensional input
  is integrable_gchi_mul_conj_line_P, which bounds

    |g_chi (onLine sigma tau)| <= C * (1 + |tau|)^(1/2)

  using the growth hypothesis hgrowth and the elementary estimate
  log y <= 4 y^(1/4) (for y >= 1), then multiplies by the (1 + |tau|)^(-2)
  decay of the line data to obtain a (1 + |tau|)^(-3/2) majorant, which is
  integrable (integrable_inv_rpow_three_halves, from integrable_one_add_norm).

* Outer integrability.  By ContourPIdent.TapplyKernel_Pkernel_eq the action of the
  P kernel is an explicit finite sum of characters,
  (2/phi) sum_chi g_chi (onLine sigma t) * Lambda_chi / (1 + onLine sigma t), with the
  numbers Lambda_chi independent of t.  Conjugating and multiplying by the line data
  turns the outer integrand into a finite sum of the one-line conjugated functionals
  PslotLineConj, so outer integrability is again a finite sum of integrable
  functions; no uniform bound and no continuity argument is needed.

The log factors are handled with the crude polynomial bound |g_chi| <= C (1+|t|)^(1/2)
rather than the sharp log^2 bound, trading a slightly worse constant for the
elementary majorant (1 + |t|)^(-3/2).
-/

/-! ## Elementary growth estimates -/

/-- log y <= 4 y^(1/4) for y >= 1. -/
theorem log_le_four_mul_rpow_quarter {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hz : (0 : ℝ) < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hypos _
  have hlog : Real.log y = 4 * Real.log (y ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hypos]
    ring
  have hle := Real.log_le_sub_one_of_pos hz
  rw [hlog]
  nlinarith

/-- 1 <= (1 + |t|)^(1/4). -/
theorem one_le_rpow_quarter_one_add_abs (t : ℝ) :
    (1 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
  Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)

/-- y^(1/2) * (y^2)^(-1) = (y^(3/2))^(-1). -/
theorem rpow_half_mul_inv_sq {y : ℝ} (hy : 0 < y) :
    y ^ (1 / 2 : ℝ) * (y ^ 2)⁻¹ = (y ^ (3 / 2 : ℝ))⁻¹ := by
  have h2 : (y : ℝ) ^ 2 = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
  rw [h2, ← Real.rpow_neg hy.le, ← Real.rpow_add hy, ← Real.rpow_neg hy.le]
  norm_num

/-- (1 + |t|)^(-3/2) is integrable on R. -/
theorem integrable_inv_rpow_three_halves :
    Integrable (fun t : ℝ => ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3 / 2 : ℝ)) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall (fun t => ?_))
  show (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) = ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]

/-- The constant in the polynomial growth bound for g_chi on the contour lines. -/
noncomputable def gchiLineConst (N : ℕ) (C_I : ℝ) : ℝ :=
  C_I * (Real.log 2 + Real.log (N : ℝ) + 4) * (5 + Real.log 2)

/-- The growth constant is nonnegative. -/
theorem gchiLineConst_nonneg {N : ℕ} (hN : 1 ≤ N) {C_I : ℝ} (hCI : 0 ≤ C_I) :
    0 ≤ gchiLineConst N C_I := by
  unfold gchiLineConst
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine mul_nonneg (mul_nonneg hCI ?_) ?_ <;> linarith

/-- Polynomial growth of g_chi on a contour line: the growth hypothesis hgrowth
(two log factors) is dominated by (1 + |t|)^(1/2). -/
theorem norm_gchi_onLine_le_rpow {N : ℕ} [NeZero N] {C_I : ℝ} (hN : 1 ≤ N) (hCI : 0 ≤ C_I)
    {α β c : ℝ}
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : σ ∈ Set.Icc (min α β) c) (t : ℝ) :
    ‖gchi N χ (onLine σ t)‖ ≤ gchiLineConst N C_I * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have hbase := hgrowth χ σ hσ t
  have hline : ((σ : ℂ) + (t : ℂ) * Complex.I) = onLine σ t := by simp [onLine]
  rw [hline] at hbase
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show (0 : ℕ) < N by omega)
  have hxpos : (0 : ℝ) < |t| + 2 := by positivity
  have hypos : (0 : ℝ) < 1 + |t| := by positivity
  have hy1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hz1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) := one_le_rpow_quarter_one_add_abs t
  have hlogy : Real.log (1 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 4 : ℝ) :=
    log_le_four_mul_rpow_quarter hy1
  have hlogN2 : 0 ≤ Real.log 2 + Real.log (N : ℝ) := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hx2 : |t| + 2 ≤ 2 * (1 + |t|) := by nlinarith [abs_nonneg t]
  have h2ypos : (0 : ℝ) < 2 * (1 + |t|) := by positivity
  have hlog1 : Real.log ((N : ℝ) * (|t| + 2))
      ≤ (Real.log 2 + Real.log (N : ℝ) + 4) * (1 + |t|) ^ (1 / 4 : ℝ) := by
    have hprodpos : (0 : ℝ) < (N : ℝ) * (|t| + 2) := mul_pos hNpos hxpos
    have hle : (N : ℝ) * (|t| + 2) ≤ (N : ℝ) * (2 * (1 + |t|)) :=
      mul_le_mul_of_nonneg_left hx2 hNpos.le
    calc Real.log ((N : ℝ) * (|t| + 2))
        ≤ Real.log ((N : ℝ) * (2 * (1 + |t|))) := Real.log_le_log hprodpos hle
      _ = Real.log (N : ℝ) + Real.log 2 + Real.log (1 + |t|) := by
          rw [Real.log_mul (ne_of_gt hNpos) (ne_of_gt h2ypos),
            Real.log_mul (by norm_num) (ne_of_gt hypos)]
          ring
      _ ≤ Real.log (N : ℝ) + Real.log 2 + 4 * (1 + |t|) ^ (1 / 4 : ℝ) := by linarith
      _ ≤ (Real.log 2 + Real.log (N : ℝ) + 4) * (1 + |t|) ^ (1 / 4 : ℝ) := by
          nlinarith [hz1, mul_nonneg hlogN2 (sub_nonneg.mpr hz1)]
  have hlog2 : 1 + Real.log (|t| + 2)
      ≤ (5 + Real.log 2) * (1 + |t|) ^ (1 / 4 : ℝ) := by
    have hle : Real.log (|t| + 2) ≤ Real.log (2 * (1 + |t|)) :=
      Real.log_le_log hxpos hx2
    have hsplit : Real.log (2 * (1 + |t|)) = Real.log 2 + Real.log (1 + |t|) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hypos)]
    have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc 1 + Real.log (|t| + 2)
        ≤ 1 + Real.log (2 * (1 + |t|)) := by linarith
      _ = 1 + (Real.log 2 + Real.log (1 + |t|)) := by rw [hsplit]
      _ ≤ 1 + (Real.log 2 + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) := by linarith
      _ ≤ (5 + Real.log 2) * (1 + |t|) ^ (1 / 4 : ℝ) := by
          nlinarith [hz1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log 2)
            (sub_nonneg.mpr hz1)]
  have hpow : (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ)
      = (1 + |t|) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hypos]
    norm_num
  have hL2nn : (0 : ℝ) ≤ 1 + Real.log (|t| + 2) := by
    have h : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  have hA0 : (0 : ℝ) ≤ Real.log 2 + Real.log (N : ℝ) + 4 := by linarith
  have hz0 : (0 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) := le_trans zero_le_one hz1
  have hprod : Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
      ≤ ((Real.log 2 + Real.log (N : ℝ) + 4) * (5 + Real.log 2))
        * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have hmul := mul_le_mul hlog1 hlog2 hL2nn (mul_nonneg hA0 hz0)
    calc Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
        ≤ ((Real.log 2 + Real.log (N : ℝ) + 4) * (1 + |t|) ^ (1 / 4 : ℝ))
          * ((5 + Real.log 2) * (1 + |t|) ^ (1 / 4 : ℝ)) := hmul
      _ = ((Real.log 2 + Real.log (N : ℝ) + 4) * (5 + Real.log 2))
          * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ)) := by ring
      _ = ((Real.log 2 + Real.log (N : ℝ) + 4) * (5 + Real.log 2))
          * (1 + |t|) ^ (1 / 2 : ℝ) := by rw [hpow]
  calc ‖gchi N χ (onLine σ t)‖
      ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := hbase
    _ = C_I * (Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))) := by ring
    _ ≤ C_I * (((Real.log 2 + Real.log (N : ℝ) + 4) * (5 + Real.log 2))
        * (1 + |t|) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hprod hCI
    _ = gchiLineConst N C_I * (1 + |t|) ^ (1 / 2 : ℝ) := by
        unfold gchiLineConst
        ring

/-! ## Continuity of g_chi on a contour line -/

/-- g_chi is continuous along a contour line in the half-plane of holomorphy. -/
theorem continuous_gchi_onLine {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {σ : ℝ}
    (hσ : 0 < σ)
    (hhol : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re}) :
    Continuous (fun t : ℝ => gchi N χ (onLine σ t)) := by
  have hf : ContinuousOn (gchi N χ) {w : ℂ | 0 < w.re} := hhol.continuousOn
  have hg : Continuous (fun t : ℝ => onLine σ t) := by unfold onLine; fun_prop
  exact hf.comp_continuous hg (fun t => by simpa [onLine] using hσ)

/-! ## One-dimensional integrability of the g_chi products -/

/-- **Integrability of one character summand on a contour line.**  Using the crude
polynomial growth bound for g_chi and the (1+|t|)^(-2) decay of the line data. -/
theorem integrable_gchi_mul_conj_line_P {N : ℕ} [NeZero N] {C_I C : ℝ} {α β c : ℝ}
    {χ : DirichletCharacter ℂ N} {σ : ℝ}
    (hN : 1 ≤ N) (hCI : 0 ≤ C_I)
    (hhol : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hσ : σ ∈ Set.Icc (min α β) c) (hσ0 : 0 < σ)
    {g : ℝ → ℂ} (hg : Continuous g)
    (hgdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2) :
    Integrable (fun t : ℝ => gchi N χ (onLine σ t) * starRingEnd ℂ (g t) / (1 + onLine σ t)) := by
  have hCg0 : 0 ≤ gchiLineConst N C_I := gchiLineConst_nonneg hN hCI
  have hdom : Integrable (fun t : ℝ =>
      gchiLineConst N C_I * C * ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹) :=
    integrable_inv_rpow_three_halves.const_mul _
  refine Integrable.mono' hdom ?_ ?_
  · have hcont1 : Continuous (fun t : ℝ => gchi N χ (onLine σ t)) :=
      continuous_gchi_onLine hσ0 hhol
    have hcont2 : Continuous (fun t : ℝ => starRingEnd ℂ (g t)) :=
      Complex.continuous_conj.comp hg
    have hden : Continuous (fun t : ℝ => (1 : ℂ) + onLine σ t) := by
      unfold onLine; fun_prop
    have hne : ∀ t : ℝ, (1 : ℂ) + onLine σ t ≠ 0 := by
      intro t hcon
      have hre := congrArg Complex.re hcon
      simp [onLine] at hre
      linarith
    exact ((hcont1.mul hcont2).div hden hne).aestronglyMeasurable
  · filter_upwards with t
    have hb := norm_gchi_onLine_le_rpow hN hCI hgrowth χ hσ t
    have hypos : (0 : ℝ) < 1 + |t| := by positivity
    have hre : (onLine σ t).re = σ := by simp [onLine]
    have hden1 : (1 : ℝ) ≤ ‖(1 : ℂ) + onLine σ t‖ := by
      have h := one_add_re_le_norm_one_add (s := onLine σ t) (by rw [hre]; linarith)
      rw [hre] at h
      linarith
    have hgt : ‖g t‖ ≤ C * ((1 + |t|) ^ 2)⁻¹ := by
      calc ‖g t‖ ≤ C / (1 + |t|) ^ 2 := hgdecay t
        _ = C * ((1 + |t|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
    have hprod_eq : (gchiLineConst N C_I * (1 + |t|) ^ (1 / 2 : ℝ))
        * (C * ((1 + |t|) ^ 2)⁻¹)
        = gchiLineConst N C_I * C * ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹ := by
      have h1 : (1 + |t|) ^ (1 / 2 : ℝ) * ((1 + |t|) ^ 2)⁻¹
          = ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹ := rpow_half_mul_inv_sq hypos
      calc (gchiLineConst N C_I * (1 + |t|) ^ (1 / 2 : ℝ))
            * (C * ((1 + |t|) ^ 2)⁻¹)
          = (gchiLineConst N C_I * C)
            * ((1 + |t|) ^ (1 / 2 : ℝ) * ((1 + |t|) ^ 2)⁻¹) := by ring
        _ = (gchiLineConst N C_I * C) * ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹ := by rw [h1]
        _ = gchiLineConst N C_I * C * ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹ := by ring
    calc ‖gchi N χ (onLine σ t) * starRingEnd ℂ (g t) / (1 + onLine σ t)‖
        = ‖gchi N χ (onLine σ t)‖ * ‖g t‖ / ‖(1 : ℂ) + onLine σ t‖ := by
            rw [norm_div, norm_mul, RCLike.norm_conj]
      _ ≤ ‖gchi N χ (onLine σ t)‖ * ‖g t‖ := by
            have hdpos : (0 : ℝ) < ‖(1 : ℂ) + onLine σ t‖ := by linarith
            rw [div_le_iff₀ hdpos]
            have hnn : (0 : ℝ) ≤ ‖gchi N χ (onLine σ t)‖ * ‖g t‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            calc ‖gchi N χ (onLine σ t)‖ * ‖g t‖
                = ‖gchi N χ (onLine σ t)‖ * ‖g t‖ * 1 := by ring
              _ ≤ ‖gchi N χ (onLine σ t)‖ * ‖g t‖ * ‖(1 : ℂ) + onLine σ t‖ :=
                  mul_le_mul_of_nonneg_left hden1 hnn
      _ ≤ (gchiLineConst N C_I * (1 + |t|) ^ (1 / 2 : ℝ)) * (C * ((1 + |t|) ^ 2)⁻¹) :=
            mul_le_mul hb hgt (norm_nonneg _)
              (mul_nonneg hCg0 (Real.rpow_nonneg (by positivity) _))
      _ = gchiLineConst N C_I * C * ((1 + |t|) ^ (3 / 2 : ℝ))⁻¹ := hprod_eq

/-! ## Inner integrability of the P kernel -/

/-- **Inner integrability of the P kernel.**  The chi-summand of Pkernel is a constant
times the conjugated Pslot integrand, so the whole kernel integrand is a finite sum of
integrable functions. -/
theorem integrable_Pkernel_mul_line {N : ℕ} [NeZero N] {C_I C : ℝ} {α β c : ℝ} {σ : ℝ}
    (hN : 1 ≤ N) (hCI : 0 ≤ C_I)
    (hhol : ∀ χ : DirichletCharacter ℂ N, DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hσ : σ ∈ Set.Icc (min α β) c) (hσ0 : 0 < σ)
    {g : ℝ → ℂ} (hg : Continuous g)
    (hgdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2) (s : ℂ) :
    Integrable (fun τ : ℝ => Pkernel N s (onLine σ τ) * g τ) := by
  classical
  have hbase : ∀ χ : DirichletCharacter ℂ N, Integrable (fun τ : ℝ =>
      starRingEnd ℂ (gchi N χ (onLine σ τ)) * g τ / (1 + starRingEnd ℂ (onLine σ τ))) :=
    fun χ => integrable_conj_PslotLine (N := N) (χ := χ) (σ := σ) (g := g)
      (integrable_gchi_mul_conj_line_P hN hCI (hhol χ) hgrowth hσ hσ0 hg hgdecay)
  have hInt : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun τ : ℝ => (if χ.Odd then PkernelTerm N χ s (onLine σ τ) else 0) * g τ) := by
    intro χ
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      have hfun : (fun τ : ℝ => PkernelTerm N χ s (onLine σ τ) * g τ)
          = fun τ : ℝ => (gchi N χ s / (1 + s)) *
              (starRingEnd ℂ (gchi N χ (onLine σ τ)) * g τ
                / (1 + starRingEnd ℂ (onLine σ τ))) := by
        funext τ
        rw [PkernelTerm]
        exact kernelTerm_mul_eq _ _ _ _ _
      rw [hfun]
      exact (hbase χ).const_mul _
    · simp [hχ]
  have hsum : Integrable (fun τ : ℝ => ∑ χ : DirichletCharacter ℂ N,
      (if χ.Odd then PkernelTerm N χ s (onLine σ τ) else 0) * g τ) :=
    integrable_finsetSum Finset.univ (fun χ _ => hInt χ)
  have hconst : Integrable (fun τ : ℝ => (2 / (Nat.totient N : ℂ)) *
      ∑ χ : DirichletCharacter ℂ N,
        (if χ.Odd then PkernelTerm N χ s (onLine σ τ) else 0) * g τ) :=
    hsum.const_mul _
  refine hconst.congr (Filter.Eventually.of_forall (fun τ => ?_))
  change (2 / (Nat.totient N : ℂ)) *
      (∑ χ : DirichletCharacter ℂ N,
        (if χ.Odd then PkernelTerm N χ s (onLine σ τ) else 0) * g τ)
    = Pkernel N s (onLine σ τ) * g τ
  rw [Pkernel_eq_sum]
  have hsm : (∑ χ : DirichletCharacter ℂ N,
      if χ.Odd then PkernelTerm N χ s (onLine σ τ) else 0) * g τ
      = ∑ χ : DirichletCharacter ℂ N,
        (if χ.Odd then PkernelTerm N χ s (onLine σ τ) else 0) * g τ := by
    rw [Finset.sum_mul]
  rw [← hsm, mul_assoc]


/-! ## Outer integrability -/

/-- **Outer integrability on one line of the contour.**  By
ContourPIdent.TapplyKernel_Pkernel_eq the action of the P kernel is an explicit finite
sum of characters with t-independent coefficients; conjugating and pairing with the
line data gives a finite sum of the one-line conjugated functionals, each of which is
integrable. -/
theorem integrable_conj_TapplyKernel_Pkernel_line {N : ℕ} [NeZero N] {C_I C_h2 : ℝ}
    {α β c : ℝ} {σ : ℝ} (hN : 1 ≤ N) (hCI : 0 ≤ C_I)
    (hhol : ∀ χ : DirichletCharacter ℂ N, DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hσ : σ ∈ Set.Icc (min α β) c) (hσ0 : 0 < σ)
    (hαmem : α ∈ Set.Icc (min α β) c) (hα : 0 < α)
    (hβmem : β ∈ Set.Icc (min α β) c) (hβ : 0 < β)
    {h : ContourFun}
    (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C_h2 / (1 + |t|) ^ 2)
    (hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C_h2 / (1 + |t|) ^ 2)
    {g : ℝ → ℂ} (hg : Continuous g)
    (hgdecay : ∀ t : ℝ, ‖g t‖ ≤ C_h2 / (1 + |t|) ^ 2) :
    Integrable (fun t : ℝ =>
      starRingEnd ℂ (TapplyKernel (fun s z => Pkernel N s z) α β (onLine σ t) h) * g t) := by
  classical
  have hintα : ∀ χ : DirichletCharacter ℂ N, Integrable (fun t : ℝ =>
      gchi N χ (onLine α t) * starRingEnd ℂ (h.1 t) / (1 + onLine α t)) :=
    fun χ => integrable_gchi_mul_conj_line_P hN hCI (hhol χ) hgrowth hαmem hα hcont1 hdecay1
  have hintβ : ∀ χ : DirichletCharacter ℂ N, Integrable (fun t : ℝ =>
      gchi N χ (onLine β t) * starRingEnd ℂ (h.2 t) / (1 + onLine β t)) :=
    fun χ => integrable_gchi_mul_conj_line_P hN hCI (hhol χ) hgrowth hβmem hβ hcont2 hdecay2
  have houtσ : ∀ χ : DirichletCharacter ℂ N, Integrable (fun t : ℝ =>
      starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
        / (1 + starRingEnd ℂ (onLine σ t))) :=
    fun χ => integrable_conj_PslotLine (N := N) (χ := χ) (σ := σ) (g := g)
      (integrable_gchi_mul_conj_line_P hN hCI (hhol χ) hgrowth hσ hσ0 hg hgdecay)
  have hpoint : ∀ t : ℝ,
      starRingEnd ℂ (TapplyKernel (fun s z => Pkernel N s z) α β (onLine σ t) h) * g t
        = (2 / (Nat.totient N : ℂ)) *
            ∑ χ : DirichletCharacter ℂ N,
              if χ.Odd then
                starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
                  * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
                      / (1 + starRingEnd ℂ (onLine σ t)))
              else 0 := by
    intro t
    rw [TapplyKernel_Pkernel_eq h hintα hintβ]
    rw [map_mul, conj_two_div_totient, map_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      simp only [map_div₀, map_mul, map_add, map_one]
      ring
    · simp [hχ]
  have hInt : ∀ χ : DirichletCharacter ℂ N, Integrable (fun t : ℝ => if χ.Odd then
      starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
        * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
            / (1 + starRingEnd ℂ (onLine σ t)))
      else 0) := by
    intro χ
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      exact (houtσ χ).const_mul _
    · simp [hχ]
  have hsum : Integrable (fun t : ℝ =>
      ∑ χ : DirichletCharacter ℂ N,
        if χ.Odd then
          starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
            * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
                / (1 + starRingEnd ℂ (onLine σ t)))
        else 0) :=
    integrable_finsetSum Finset.univ (fun χ _ => hInt χ)
  have hfinal : Integrable (fun t : ℝ =>
      (2 / (Nat.totient N : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N,
          if χ.Odd then
            starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
              * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
                  / (1 + starRingEnd ℂ (onLine σ t)))
          else 0) :=
    hsum.const_mul _
  exact hfinal.congr (Filter.Eventually.of_forall (fun t => (hpoint t).symm))

/-! ## The integrability package for the P block -/

/-- **The P block is in the integrability package.**  For band-limited contour data whose
two lines lie in the strip where all g_chi are holomorphic, the kernel Pkernel
satisfies all six integrability conditions of KernelIntegrable. -/
theorem kernelIntegrable_Pkernel {N M : ℕ} [NeZero N] {α β c C_I C_h2 C_h4 K Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (hN : 1 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N, DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))) :
    KernelIntegrable (fun s z => Pkernel N s z) α β h := by
  -- The hypotheses hc, hC2, hC4 belong to the interface of the hIntP slot but are not
  -- needed by the integrability estimate itself; they are referenced here so that the
  -- statement keeps exactly the requested shape.
  have hcpos : (1 / 2 : ℝ) < c := hc
  have hC2nn : (0 : ℝ) ≤ C_h2 := hC2
  have hC4nn : (0 : ℝ) ≤ C_h4 := hC4
  have hαmem : α ∈ Set.Icc (min α β) c := ⟨min_le_left α β, hαc⟩
  have hβmem : β ∈ Set.Icc (min α β) c := ⟨min_le_right α β, hβc⟩
  have hcont1 : Continuous h.1 := bandContour_continuous_line1 B
  have hcont2 : Continuous h.2 := bandContour_continuous_line2 B
  have hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C_h2 / (1 + |t|) ^ 2 := bandContour_decay_line1 B hαc
  have hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C_h2 / (1 + |t|) ^ 2 := bandContour_decay_line2 B hβc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact integrable_Pkernel_mul_line (N := N) (C_I := C_I) (C := C_h2)
      (α := α) (β := β) (c := c) (σ := α) hN hCI hgchi_hol hgrowth hαmem hα
      hcont1 hdecay1 (onLine α t)
  · intro t
    exact integrable_Pkernel_mul_line (N := N) (C_I := C_I) (C := C_h2)
      (α := α) (β := β) (c := c) (σ := β) hN hCI hgchi_hol hgrowth hβmem hβ
      hcont2 hdecay2 (onLine α t)
  · intro t
    exact integrable_Pkernel_mul_line (N := N) (C_I := C_I) (C := C_h2)
      (α := α) (β := β) (c := c) (σ := α) hN hCI hgchi_hol hgrowth hαmem hα
      hcont1 hdecay1 (onLine β t)
  · intro t
    exact integrable_Pkernel_mul_line (N := N) (C_I := C_I) (C := C_h2)
      (α := α) (β := β) (c := c) (σ := β) hN hCI hgchi_hol hgrowth hβmem hβ
      hcont2 hdecay2 (onLine β t)
  · exact integrable_conj_TapplyKernel_Pkernel_line (N := N) (C_I := C_I) (C_h2 := C_h2)
      (α := α) (β := β) (c := c) (σ := α) hN hCI hgchi_hol hgrowth hαmem hα
      hαmem hα hβmem hβ hcont1 hcont2 hdecay1 hdecay2 hcont1 hdecay1
  · exact integrable_conj_TapplyKernel_Pkernel_line (N := N) (C_I := C_I) (C_h2 := C_h2)
      (α := α) (β := β) (c := c) (σ := β) hN hCI hgchi_hol hgrowth hβmem hβ
      hαmem hα hβmem hβ hcont1 hcont2 hdecay1 hdecay2 hcont2 hdecay2

/-- **Packaged form.**  The integrability of the P block, quantified over all
band-limited contour elements; this is the shape of the hIntP hypothesis slot in
ContourFinal.T_N_quadForm_vanishes_on_band. -/
theorem kernelIntegrable_Pkernel_forall {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N, DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => Pkernel N s z) α β h :=
  fun _ B => kernelIntegrable_Pkernel B hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth

end BandCollapse