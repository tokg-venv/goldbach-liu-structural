/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourTruncation
import BandLimitedContour
import Mathlib

/-!
# Band-limited holomorphic test functions

`ContourTruncation.HlineOf_eq_zero_of_band` needs two hypotheses on the vertical
restriction `t ↦ h(σ+it)`: integrability, and frequency support in `[-Ξ, Ξ]`.
They are hypotheses there because the paper's test function is a Schwartz
function on the contour; this file supplies a concrete class of *holomorphic* `h`
for which both hold, so the band-limit input is no longer an assumption.

The class is

  `holBand Ψ s = ∫ ξ, Ψ ξ * exp (2π ξ s)`,

with `Ψ` smooth and compactly supported in `[-Ξ, Ξ]`.  On the vertical line
`s = σ + it` the integrand is `Ψ ξ e^{2πξσ} e^{2πiξt}`, so the restriction is the
inverse Fourier transform of `ξ ↦ Ψ ξ e^{2πξσ}`, whose support is that of `Ψ`:

* `holBand_line_eq_fourierInv` — the restriction is `𝓕⁻ Ψ_σ`;
* `holBand_integrable_line` — integrability (Schwartz density);
* `holBand_fourierSupported_line` — frequency support in `[-Ξ, Ξ]`.

The `2π` in the definition is Mathlib's Fourier convention; with it the band of
the restriction is the support of `Ψ` up to the factor `2π`, which only makes the
vanishing statement stronger.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped Topology FourierTransform SchwartzMap

namespace BandCollapse

/-- **A band-limited holomorphic test function**: the Laplace–Fourier transform
of a compactly supported density. -/
noncomputable def holBand (Ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ ξ : ℝ, Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s)

/-- The density of the restriction to the line `Re s = σ`. -/
noncomputable def holBandDensity (Ψ : ℝ → ℂ) (σ : ℝ) (ξ : ℝ) : ℂ :=
  Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * (σ : ℂ))

/-- `ξ ↦ Ψ ξ * exp (2π ξ σ)` is smooth when `Ψ` is. -/
lemma contDiff_holBandDensity {Ψ : ℝ → ℂ} (hΨsmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ) (σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (holBandDensity Ψ σ) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => 2 * Real.pi * (ξ : ℂ) * (σ : ℂ)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => (ξ : ℂ)) := Complex.ofRealCLM.contDiff
    have := (contDiff_const (c := (2 * Real.pi * (σ : ℂ)))).mul h1
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  exact hΨsmooth.mul (Complex.contDiff_exp.comp hlin)

/-- The density inherits compact support from `Ψ`. -/
lemma hasCompactSupport_holBandDensity {Ψ : ℝ → ℂ} (hΨ : HasCompactSupport Ψ) (σ : ℝ) :
    HasCompactSupport (holBandDensity Ψ σ) := by
  refine hΨ.mono ?_
  intro ξ hξ
  exact fun hzero => hξ (by simp [holBandDensity, hzero])

/-- **The vertical restriction is `𝓕⁻` of the modulated density.** -/
theorem holBand_line_eq_fourierInv (Ψ : ℝ → ℂ) (σ t : ℝ) :
    holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)
      = 𝓕⁻ (holBandDensity Ψ σ) t := by
  rw [Real.fourierInv_eq']
  unfold holBand holBandDensity
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  simp only [Real.inner_apply, smul_eq_mul]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * (ξ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))
      = Complex.exp (2 * (Real.pi : ℂ) * (ξ : ℂ) * (σ : ℂ))
        * Complex.exp ((↑(2 * Real.pi * (ξ * t)) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  push_cast
  ring

/-! ## Integrability and the band limit -/

/-- **Integrability on the line.**  The restriction is the inverse Fourier
transform of a Schwartz density, hence integrable. -/
theorem holBand_integrable_line {Ψ : ℝ → ℂ}
    (hΨ : HasCompactSupport Ψ) (hΨsmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ) (σ : ℝ) :
    Integrable (fun t : ℝ => holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let hschwartz : 𝓢(ℝ, ℂ) :=
    (hasCompactSupport_holBandDensity hΨ σ).toSchwartzMap
      (contDiff_holBandDensity hΨsmooth σ)
  have hcoe : (fun t : ℝ => holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I))
      = ⇑((𝓕⁻ hschwartz : 𝓢(ℝ, ℂ))) := by
    funext t
    have hdef : ⇑hschwartz = holBandDensity Ψ σ := rfl
    rw [holBand_line_eq_fourierInv, SchwartzMap.fourierInv_coe, hdef]
  refine (integrable_fourierInv hschwartz).congr (Filter.Eventually.of_forall (fun t => ?_))
  exact congrFun hcoe.symm t

/-- **The band limit.**  If the density is supported in the band of radius
`bandRadius Ξ = Ξ/(2π)`, the restriction to any vertical line has frequency
support in `[-Ξ, Ξ]`.

This is `BandLimitedContour.fourierSupported_fourierInv` applied to the density;
the only work is the bookkeeping of the coercion between `𝓕⁻` on `𝓢(ℝ,ℂ)` and
`𝓕⁻` on functions. -/
theorem holBand_fourierSupported_line {Ψ : ℝ → ℂ} {Ξ : ℝ}
    (hΨ : HasCompactSupport Ψ) (hΨsmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΞ : 0 ≤ Ξ) (hΨsupp : ∀ ξ : ℝ, bandRadius Ξ < |ξ| → Ψ ξ = 0) (σ : ℝ) :
    FourierSupported Ξ (fun t : ℝ => holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hb : (0 : ℝ) ≤ bandRadius Ξ := by unfold bandRadius; positivity
  intro η hη
  let hschwartz : 𝓢(ℝ, ℂ) :=
    (hasCompactSupport_holBandDensity hΨ σ).toSchwartzMap
      (contDiff_holBandDensity hΨsmooth σ)
  have hcoe : (fun t : ℝ => holBand Ψ ((σ : ℂ) + (t : ℂ) * Complex.I))
      = ⇑((𝓕⁻ hschwartz : 𝓢(ℝ, ℂ))) := by
    funext t
    have hdef : ⇑hschwartz = holBandDensity Ψ σ := rfl
    rw [holBand_line_eq_fourierInv, SchwartzMap.fourierInv_coe, hdef]
  have hsupp : tsupport hschwartz ⊆ Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ) := by
    change closure (Function.support hschwartz) ⊆ Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    have hne : holBandDensity Ψ σ x ≠ 0 := hx
    have hψ : Ψ x ≠ 0 := by
      intro h0
      exact hne (by simp [holBandDensity, h0])
    by_contra hnot
    rw [Set.mem_Icc, not_and_or] at hnot
    rcases hnot with h | h
    · have hlt : x < -(bandRadius Ξ) := not_le.mp h
      exact hψ (hΨsupp x (by rw [abs_of_neg (by linarith)]; linarith))
    · have hlt : bandRadius Ξ < x := not_le.mp h
      exact hψ (hΨsupp x (by rw [abs_of_pos (by linarith)]; linarith))
  rw [hcoe]
  exact fourierSupported_fourierInv (Ψ := hschwartz) hsupp η hη

/-! ## Holomorphy -/

/-- **`holBand Ψ` is entire.**  Differentiate under the integral: the derivative
in `s` of `Ψ ξ exp (2π ξ s)` is `2π ξ Ψ ξ exp (2π ξ s)`, dominated on a ball
around `s₀` by `2π |ξ| ‖Ψ ξ‖ exp (2π |ξ| (‖s₀‖+1))`, which is continuous with
compact support, hence integrable. -/
theorem holBand_differentiableAt {Ψ : ℝ → ℂ} (hΨ : HasCompactSupport Ψ)
    (hΨsmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ) (s₀ : ℂ) :
    DifferentiableAt ℂ (holBand Ψ) s₀ := by
  have hΨcont : Continuous Ψ := hΨsmooth.continuous
  -- the family, its derivative, and a dominating function
  set F : ℂ → ℝ → ℂ := fun s ξ => Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s) with hF
  set F' : ℂ → ℝ → ℂ :=
    fun s ξ => (2 * Real.pi * (ξ : ℂ)) * (Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s))
    with hF'
  set bound : ℝ → ℝ :=
    fun ξ => (2 * Real.pi * |ξ|) * ‖Ψ ξ‖ * Real.exp (2 * Real.pi * |ξ| * (‖s₀‖ + 1))
    with hbounddef
  have hbound_cs : HasCompactSupport bound := by
    refine hΨ.mono ?_
    intro ξ hξ
    exact fun h0 => hξ (by simp [hbounddef, h0])
  have hbound_int : Integrable bound :=
    (by fun_prop : Continuous bound).integrable_of_hasCompactSupport hbound_cs
  -- the derivative, as a `HasDerivAt`
  have hdiff : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun s : ℂ => F s ξ) (F' s ξ) s := by
    refine Filter.Eventually.of_forall (fun ξ s _ => ?_)
    have h1 : HasDerivAt (fun s : ℂ => 2 * Real.pi * (ξ : ℂ) * s)
        (2 * Real.pi * (ξ : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * (ξ : ℂ))
    have h2 : HasDerivAt (fun s : ℂ => Complex.exp (2 * Real.pi * (ξ : ℂ) * s))
        (Complex.exp (2 * Real.pi * (ξ : ℂ) * s) * (2 * Real.pi * (ξ : ℂ))) s := h1.cexp
    have h3 := h2.const_mul (Ψ ξ)
    show HasDerivAt (fun s : ℂ => Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s))
      ((2 * Real.pi * (ξ : ℂ)) * (Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s))) s
    convert h3 using 1
    ring
  -- the domination
  have hbound : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ s ∈ Metric.ball s₀ 1, ‖F' s ξ‖ ≤ bound ξ := by
    refine Filter.Eventually.of_forall (fun ξ s hs => ?_)
    have h1 : ‖(2 * (Real.pi : ℂ) * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
      rw [norm_mul, norm_mul]
      simp [Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖Complex.exp (2 * (Real.pi : ℂ) * (ξ : ℂ) * s)‖
        = Real.exp (2 * Real.pi * (ξ * s.re)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, mul_assoc]
    have hnorm : ‖F' s ξ‖ = (2 * Real.pi * |ξ|) * ‖Ψ ξ‖ * Real.exp (2 * Real.pi * (ξ * s.re)) := by
      rw [hF', norm_mul, h1, norm_mul, h2]
      ring
    rw [hnorm]
    have hs' : ‖s - s₀‖ < 1 := by
      have h := hs
      rw [Metric.mem_ball, dist_eq_norm] at h
      exact h
    have hsplit : s = s₀ + (s - s₀) := by ring
    have hre_eq : s.re = s₀.re + (s - s₀).re := by rw [hsplit]; simp
    have hre : s.re ≤ ‖s₀‖ + 1 := by
      have h1 : s₀.re ≤ ‖s₀‖ := Complex.re_le_norm s₀
      have h2 : (s - s₀).re ≤ ‖s - s₀‖ := Complex.re_le_norm _
      rw [hre_eq]; linarith
    have hre' : -(‖s₀‖ + 1) ≤ s.re := by
      have h1 : -‖s₀‖ ≤ s₀.re := by
        have := Complex.abs_re_le_norm s₀
        linarith [neg_abs_le s₀.re]
      have h2 : -‖s - s₀‖ ≤ (s - s₀).re := by
        have := Complex.abs_re_le_norm (s - s₀)
        linarith [neg_abs_le (s - s₀).re]
      rw [hre_eq]; linarith
    have hexp_le : Real.exp (2 * Real.pi * (ξ * s.re))
        ≤ Real.exp (2 * Real.pi * |ξ| * (‖s₀‖ + 1)) := by
      apply Real.exp_le_exp.mpr
      have h1 : ξ * s.re ≤ |ξ| * (‖s₀‖ + 1) := by
        calc ξ * s.re ≤ |ξ * s.re| := le_abs_self _
          _ = |ξ| * |s.re| := abs_mul _ _
          _ ≤ |ξ| * (‖s₀‖ + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_le]
              exact ⟨hre', hre⟩
      nlinarith [Real.pi_pos, abs_nonneg ξ, h1]
    have hnn : (0 : ℝ) ≤ (2 * Real.pi * |ξ|) * ‖Ψ ξ‖ := by positivity
    exact mul_le_mul_of_nonneg_left hexp_le hnn
  -- measurability
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume : Measure ℝ) := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have : Continuous (fun ξ : ℝ => Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s)) := by fun_prop
    simpa [hF] using this.aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume : Measure ℝ) := by
    have : Continuous (fun ξ : ℝ => Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s₀)) := by fun_prop
    refine this.integrable_of_hasCompactSupport ?_
    refine hΨ.mono ?_
    intro ξ hξ h0
    exact hξ (by simp [h0])
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume : Measure ℝ) := by
    have : Continuous (fun ξ : ℝ =>
        (2 * Real.pi * (ξ : ℂ)) * (Ψ ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * s₀))) := by fun_prop
    simpa [hF'] using this.aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ one_pos) hF_meas hF_int hF'_meas
    hbound hbound_int hdiff
  have hfun : (fun s : ℂ => ∫ ξ : ℝ, F s ξ) = holBand Ψ := by
    funext s
    rfl
  rw [hfun] at this
  exact this.2.differentiableAt

/-- **`holBand Ψ` is holomorphic on every strip.** -/
theorem holBand_differentiableOn {Ψ : ℝ → ℂ} (hΨ : HasCompactSupport Ψ)
    (hΨsmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ) :
    DifferentiableOn ℂ (holBand Ψ) {w : ℂ | 0 < w.re} :=
  fun s _ => (holBand_differentiableAt hΨ hΨsmooth s).differentiableWithinAt

/-! ## The truncation hypothesis, discharged -/

/-- **`HlineOf` vanishes beyond the band for the class `holBand`.**  This is
`ContourTruncation.HlineOf_eq_zero_of_band` with both hypotheses supplied by the
construction: integrability and band-limitedness of the vertical restriction. -/
theorem holBand_HlineOf_eq_zero {Ψ : ℝ → ℂ} {Ξ α : ℝ}
    (hΨ : HasCompactSupport Ψ) (hΨsmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΞ : 0 ≤ Ξ)
    (hΨsupp : ∀ ξ : ℝ, bandRadius Ξ < |ξ| → Ψ ξ = 0)
    (hα : -1 < α)
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HlineOf (holBand Ψ) α n = 0 :=
  HlineOf_eq_zero_of_band hα
    (holBand_integrable_line hΨ hΨsmooth α)
    (holBand_fourierSupported_line hΨ hΨsmooth hΞ hΨsupp α) hn

end BandCollapse
