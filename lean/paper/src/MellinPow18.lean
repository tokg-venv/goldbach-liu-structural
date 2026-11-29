import MellinPow17
import MellinDecayTwo

namespace BandCollapse

open MeasureTheory

/-- **Reflection invariance on the real line**: `∫ F(c - t) dt = ∫ F t dt`. -/
theorem integral_comp_sub_rev {F : ℝ → ℂ} (c : ℝ) :
    (∫ t : ℝ, F (c - t)) = ∫ t : ℝ, F t := by
  have h1 : (∫ t : ℝ, F (c - t)) = ∫ t : ℝ, (fun x : ℝ => F (c + x)) (-t) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [sub_eq_add_neg]
  rw [h1, MeasureTheory.integral_neg_eq_self (fun x : ℝ => F (c + x)) (volume : Measure ℝ)]
  have h2 : (∫ x : ℝ, F (c + x)) = ∫ x : ℝ, F (x + c) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_comm]
  rw [h2]
  exact MeasureTheory.integral_add_right_eq_self F c

/-- **The symmetry `s <-> w - s` of the `C0` contour integrand**, on the line `Re w = 2 sigma`.

There the map `t -> Im w - t` sends `s = sigma + it` to `w - s`, so replacing the Beta factor
`B(1/2-s, w)` by its image `B(1/2-w+s, w)` leaves the integral unchanged.  This is the paper's
step 'On Re w = 2 sigma, replacing s by w - s gives the second Beta term for C0'. -/
theorem contourB_symm {Φ : ℝ → ℂ} {σ : ℝ} {w : ℂ} (hσw : 2 * σ = w.re) :
    (∫ t : ℝ, mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
          * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w))
      = ∫ t : ℝ, mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
            * Beta (1 / 2 - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
  have hc := integral_comp_sub_rev (F := fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
        * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w)) (c := w.im)
  rw [← hc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  -- at w.im - t:  sigma + i(w.im - t) = w - (sigma + i t) since 2 sigma = Re w
  have hs : (σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I
      = w - ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
  have hs' : w - ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)
      = (σ : ℂ) + (t : ℂ) * Complex.I := by
    rw [hs]
    ring
  change mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)
        * (mellin Φ (w - ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I))
          * Beta (1 / 2 - ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) w)
      = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
          * Beta (1 / 2 - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) w)
  rw [hs', hs]
  ring

end BandCollapse
