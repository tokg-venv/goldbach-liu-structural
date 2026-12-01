import Mathlib

/-!
# The Fourier--Laplace transform `U_H`: a first estimate

Li--Liu Lemma 5.2 states that

    (U_H psi)(s) = (2 pi)^(-1/2) int_tau psi(tau) e^(s tau) dtau

is unitary onto the Hardy space of the strip.  The holomorphy half needs
differentiation under the integral sign; several attempts through Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` did not go through, and the
attempt was withdrawn rather than left as a `sorry`.

What is kept is the estimate that every such attempt needs: the exponential
factor is bounded by the exponential of `||z|| |tau|`. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **The Fourier--Laplace transform `U_H`** of Li--Liu (5.2). -/
noncomputable def UH (ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ∫ τ : ℝ, ψ τ * Complex.exp (s * τ)

/-- **The exponential factor is bounded by `exp (||z|| |tau|)`.** -/
theorem norm_exp_mul_le (z : ℂ) (τ : ℝ) :
    ‖Complex.exp (z * τ)‖ ≤ Real.exp (‖z‖ * |τ|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h : (z * τ).re = z.re * τ := by simp
  rw [h]
  calc z.re * τ ≤ |z.re * τ| := le_abs_self _
    _ = |z.re| * |τ| := abs_mul _ _
    _ ≤ ‖z‖ * |τ| := by
        have h1 := Complex.abs_re_le_norm z
        have h2 : (0:ℝ) ≤ |τ| := abs_nonneg τ
        exact mul_le_mul_of_nonneg_right h1 h2

/-- Consequently the integrand of `U_H` is dominated by an integrable
quantity on any ball of `s`. -/
theorem norm_integrand_le {ψ : ℝ → ℂ} {_R : ℝ} (z : ℂ) (τ : ℝ) :
    ‖ψ τ * Complex.exp (z * τ)‖ ≤ ‖ψ τ‖ * Real.exp (‖z‖ * |τ|) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_mul_le z τ) (norm_nonneg _)

/-- **`U_H psi` is entire**, for `psi` continuous, integrable, and supported
in `[-R, R]`.  This is the holomorphy half of Li--Liu Lemma 5.2.

The support hypothesis makes the dominated-convergence proof work: on
`[-R, R]` the exponential factor is bounded by `exp (||s|| R)`, so the
dominating function is a constant multiple of `||psi||`, integrable by
hypothesis. -/
theorem UH_differentiable {ψ : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hψ : Continuous ψ) (hint : Integrable ψ)
    (hsupp : ∀ τ : ℝ, R < |τ| → ψ τ = 0) :
    Differentiable ℂ (UH ψ) := by
  have hderiv : ∀ (s₀ : ℂ), HasDerivAt (fun z : ℂ => ∫ τ : ℝ, ψ τ * Complex.exp (z * τ))
      (∫ τ : ℝ, ψ τ * (τ : ℂ) * Complex.exp (s₀ * τ)) s₀ := by
    intro s₀
    have hc : (0:ℝ) ≤ Real.exp (‖s₀‖ * R) := (Real.exp_pos _).le
    have hF_int : Integrable (fun τ : ℝ => ψ τ * Complex.exp (s₀ * τ)) := by
      refine Integrable.mono (g := fun τ : ℝ => Real.exp (‖s₀‖ * R) * ‖ψ τ‖)
        (hint.norm.const_mul _) ?_ ?_
      · fun_prop
      · filter_upwards with τ
        by_cases hτ : R < |τ|
        · have h0 : ψ τ = 0 := hsupp τ hτ
          simp [h0]
        · push Not at hτ
          rw [norm_mul]
          have hexp : ‖Complex.exp (s₀ * τ)‖ ≤ Real.exp (‖s₀‖ * |τ|) := norm_exp_mul_le s₀ τ
          have hexp2 : Real.exp (‖s₀‖ * |τ|) ≤ Real.exp (‖s₀‖ * R) := by
            apply Real.exp_le_exp.mpr
            have h1 : (0:ℝ) ≤ ‖s₀‖ := norm_nonneg s₀
            nlinarith [abs_nonneg τ]
          calc ‖ψ τ‖ * ‖Complex.exp (s₀ * τ)‖
              ≤ ‖ψ τ‖ * Real.exp (‖s₀‖ * |τ|) :=
                mul_le_mul_of_nonneg_left hexp (norm_nonneg (ψ τ))
            _ ≤ ‖ψ τ‖ * Real.exp (‖s₀‖ * R) :=
                mul_le_mul_of_nonneg_left hexp2 (norm_nonneg (ψ τ))
            _ = Real.exp (‖s₀‖ * R) * ‖ψ τ‖ := by ring
            _ ≤ ‖Real.exp (‖s₀‖ * R) * ‖ψ τ‖‖ := le_abs_self _
    have hbound_int : Integrable (fun τ : ℝ =>
        (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) * ‖ψ τ‖) :=
      hint.norm.const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ))
      (F := fun z τ => ψ τ * Complex.exp (z * τ))
      (F' := fun z τ => ψ τ * (τ : ℂ) * Complex.exp (z * τ))
      (s := Metric.ball s₀ 1) (x₀ := s₀) (bound := fun τ =>
        (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) * ‖ψ τ‖)
      (Metric.ball_mem_nhds s₀ zero_lt_one)
      (Filter.Eventually.of_forall fun z =>
        (by fun_prop : Continuous fun τ : ℝ => ψ τ * Complex.exp (z * τ)).aestronglyMeasurable)
      hF_int
      (by fun_prop : Continuous fun τ : ℝ =>
        ψ τ * (τ : ℂ) * Complex.exp (s₀ * τ)).aestronglyMeasurable
      ?_ hbound_int ?_).2
    · filter_upwards with τ z hz
      have hz' : ‖z‖ ≤ ‖s₀‖ + 1 := by
        have h1 : ‖z - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖s₀ + (z - s₀)‖ := by ring_nf
          _ ≤ ‖s₀‖ + ‖z - s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + 1 := by linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hτ : R < |τ|
      · have h0 : ψ τ = 0 := hsupp τ hτ
        simp [h0]
      · push Not at hτ
        have habs : |τ| ≤ R + 1 := by linarith [abs_nonneg τ]
        have hR1 : (0:ℝ) < R + 1 := by linarith
        have hexp : ‖Complex.exp (z * τ)‖ ≤ Real.exp ((‖s₀‖ + 1) * (R + 1)) := by
          refine (norm_exp_mul_le z τ).trans ?_
          apply Real.exp_le_exp.mpr
          exact mul_le_mul hz' habs (abs_nonneg τ) (by positivity)
        have h1 : (0:ℝ) ≤ ‖ψ τ‖ := norm_nonneg _
        have h2 : (0:ℝ) ≤ ‖Complex.exp (z * τ)‖ := norm_nonneg _
        have hmul : ‖ψ τ‖ * |τ| * ‖Complex.exp (z * τ)‖
            ≤ ‖ψ τ‖ * (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) := by
          have e1 : |τ| * ‖Complex.exp (z * τ)‖
              ≤ (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) :=
            mul_le_mul habs hexp h2 (by linarith)
          calc ‖ψ τ‖ * |τ| * ‖Complex.exp (z * τ)‖
              = ‖ψ τ‖ * (|τ| * ‖Complex.exp (z * τ)‖) := by ring
            _ ≤ ‖ψ τ‖ * ((R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1))) :=
                mul_le_mul_of_nonneg_left e1 h1
            _ = ‖ψ τ‖ * (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) := by ring
        calc ‖ψ τ‖ * |τ| * ‖Complex.exp (z * τ)‖
            ≤ ‖ψ τ‖ * (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) := hmul
          _ = (R + 1) * Real.exp ((‖s₀‖ + 1) * (R + 1)) * ‖ψ τ‖ := by ring
    · filter_upwards with τ z hz
      have h1 : HasDerivAt (fun w : ℂ => w * (τ : ℂ)) (τ : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (τ : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w * (τ : ℂ)))
          (Complex.exp (z * (τ : ℂ)) * (τ : ℂ)) z :=
        (Complex.hasDerivAt_exp (z * (τ : ℂ))).comp z h1
      have h3 : HasDerivAt (fun w : ℂ => ψ τ * Complex.exp (w * (τ : ℂ)))
          (ψ τ * (Complex.exp (z * (τ : ℂ)) * (τ : ℂ))) z := h2.const_mul (ψ τ)
      convert h3 using 1
      ring
  intro s₀
  have h := hderiv s₀
  have h2 : HasDerivAt (UH ψ) _ s₀ := h.const_mul _
  exact h2.differentiableAt

/-! ## Linearity of `U_H` -/

/-- **`U_H` of the zero function is zero.** -/
theorem UH_zero (s : ℂ) : UH (fun _ => (0:ℂ)) s = 0 := by
  unfold UH
  simp

/-- **`U_H` is additive**, whenever the two integrands are integrable.  The
integrability is carried explicitly because it is a property of the pair
`(psi, s)`; for supported `psi` it is discharged by the estimates in
`UH_differentiable`. -/
theorem UH_add_of_integrable {ψ φ : ℝ → ℂ} {s : ℂ}
    (hψ : Integrable (fun τ : ℝ => ψ τ * Complex.exp (s * τ)))
    (hφ : Integrable (fun τ : ℝ => φ τ * Complex.exp (s * τ))) :
    UH (ψ + φ) s = UH ψ s + UH φ s := by
  unfold UH
  have h1 : (fun τ : ℝ => (ψ + φ) τ * Complex.exp (s * τ))
      = (fun τ : ℝ => ψ τ * Complex.exp (s * τ) + φ τ * Complex.exp (s * τ)) := by
    funext τ
    simp [Pi.add_apply, add_mul]
  rw [h1, MeasureTheory.integral_add hψ hφ]
  ring

/-- **`U_H` is homogeneous.** -/
theorem UH_smul_of_integrable (c : ℂ) {ψ : ℝ → ℂ} {s : ℂ}
    (_hψ : Integrable (fun τ : ℝ => ψ τ * Complex.exp (s * τ))) :
    UH (fun τ => c * ψ τ) s = c * UH ψ s := by
  unfold UH
  have h1 : (fun τ : ℝ => (fun τ => c * ψ τ) τ * Complex.exp (s * τ))
      = (fun τ : ℝ => c * (ψ τ * Complex.exp (s * τ))) := by
    funext τ
    ring
  rw [h1, MeasureTheory.integral_const_mul]
  ring

/-! ## The isometry (5.3) reduces to Plancherel

For fixed `x`, `(U_H psi)(x + it) = (2 pi)^(-1/2) int_tau f_x(tau)
exp (2 pi i t tau) dtau` with `f_x tau = psi tau * exp (x tau)`, i.e. the
inverse Fourier transform of `f_x` at frequency `t/(2 pi)`.  With Mathlib's
convention `f_hat xi = int f tau exp (-2 pi i xi tau) dtau` and the
substitution `xi = -t/(2 pi)`,

    int_t |(U_H psi)(x + it)|^2 dt
      = (1/(2 pi)) * int_xi |f_hat xi|^2 * (2 pi) dxi
      = int_xi |f_hat xi|^2 dxi = int_tau |f_x tau|^2 dtau,

so the `2 pi` from `dt` cancels the square of the normalisation and (5.3)
carries no residual constant.  Plancherel itself is Mathlib's
`MeasureTheory.Lp.norm_fourier_eq`. -/

/-- **Plancherel.**  Mathlib's `L^2` Fourier transform is an isometry. -/
theorem plancherel (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ‖(𝓕 f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))‖ = ‖f‖ :=
  MeasureTheory.Lp.norm_fourier_eq f

end BandCollapse
