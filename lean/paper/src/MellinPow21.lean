import MellinPow20
import BetaBound

namespace BandCollapse

open MeasureTheory

/-- **`cA` is integrable on the line `Re s = sigma` when `Re w = 2 sigma`.

Bound: |PhiTilde(s)| <= C/(1+t^2), |PhiTilde(w-s)| <= C/(1+(Im w - t)^2) (both real parts are
sigma), and |B(1/2-s, w)| <= B0; the second factor is <= its maximum C, so the product is
dominated by a constant times 1/(1+t^2). -/
theorem integrable_cA {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hσw : 2 * σ = w.re) (hσ2 : σ < 1 / 2) (hw : 0 < w.re)
    (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hmeas : AEStronglyMeasurable (cA Φ σ w) (volume : Measure ℝ)) :
    Integrable (cA Φ σ w) (volume : Measure ℝ) := by
  obtain ⟨C, hC⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := σ) hσ hM₂ hsupp₂ hsupp
    hsupp' hdiff hcd hdiff' hcd'
  have hCnn : (0 : ℝ) ≤ C := by
    have h0 := hC 0
    have h' : ‖mellin Φ ((σ : ℂ) + (0 : ℝ) * Complex.I)‖ ≤ C := by simpa using h0
    exact le_trans (norm_nonneg _) h'
  set B₀ : ℝ := ∫ x in (0 : ℝ)..1, x ^ ((1 / 2 - σ) - 1) * (1 - x) ^ (w.re - 1) with hB₀
  have hB₀nn : (0 : ℝ) ≤ B₀ := by
    rw [hB₀]
    refine intervalIntegral.integral_nonneg (by norm_num) (fun x hx => ?_)
    have hx1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hx1 _)
  have hBbound : ∀ t : ℝ, ‖Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w‖ ≤ B₀ := by
    intro t
    have h1 : (0 : ℝ) < (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    have h := norm_Beta_le (s := 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) (t := w) h1 hw
    rw [hB₀]
    refine le_trans h (le_of_eq ?_)
    have hfun : (fun x : ℝ => x ^ ((1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re - 1)
        * (1 - x) ^ (w.re - 1))
        = fun x : ℝ => x ^ ((1 / 2 - σ) - 1) * (1 - x) ^ (w.re - 1) := by
      funext x
      have hexp : ((1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re - 1) = (1 / 2 - σ) - 1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
        have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        rw [hhalf]
        ring
      rw [hexp]
    rw [hfun]
  have hsecond : ∀ t : ℝ, ‖mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ C / (1 + (w.im - t) ^ 2) := by
    intro t
    have hs : w - ((σ : ℂ) + (t : ℂ) * Complex.I)
        = (σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
        linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
        ring
    rw [hs]
    exact hC (w.im - t)
  set D : ℝ := C * (C * B₀) with hD
  have hDnn : (0 : ℝ) ≤ D := mul_nonneg hCnn (mul_nonneg hCnn hB₀nn)
  have hdom : Integrable (fun t : ℝ => D / (1 + t ^ 2)) (volume : Measure ℝ) := by
    have h := integrable_inv_one_add_sq.const_mul D
    simpa only [div_eq_mul_inv, mul_comm] using h
  refine hdom.mono' hmeas ?_
  filter_upwards with t
  have h1 : ‖cA Φ σ w t‖
      ≤ (C / (1 + t ^ 2)) * ((C / (1 + (w.im - t) ^ 2)) * B₀) := by
    have hfirst : ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := hC t
    rw [cA, norm_mul, norm_mul]
    refine mul_le_mul hfirst ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (div_nonneg hCnn (by positivity))
    exact mul_le_mul (hsecond t) (hBbound t) (norm_nonneg _)
      (div_nonneg hCnn (by positivity))
  refine le_trans h1 ?_
  have h2 : (C / (1 + (w.im - t) ^ 2)) ≤ C := by
    have : (0 : ℝ) < 1 + (w.im - t) ^ 2 := by positivity
    rw [div_le_iff₀ this]
    nlinarith [hCnn, sq_nonneg (w.im - t)]
  have h3 : (C / (1 + t ^ 2)) * ((C / (1 + (w.im - t) ^ 2)) * B₀) ≤ D / (1 + t ^ 2) := by
    rw [hD]
    have hkey : (C / (1 + (w.im - t) ^ 2)) * B₀ ≤ C * B₀ :=
      mul_le_mul_of_nonneg_right h2 hB₀nn
    have hAeq : C * (C * B₀) / (1 + t ^ 2) = (C / (1 + t ^ 2)) * (C * B₀) := by ring
    rw [hAeq]
    exact mul_le_mul_of_nonneg_left hkey (div_nonneg hCnn (by positivity))
  exact h3

end BandCollapse
