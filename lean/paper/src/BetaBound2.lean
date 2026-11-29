import BetaBound

namespace BandCollapse

open MeasureTheory

open MeasureTheory in
/-- **`K_-` is bounded along a vertical contour.**  With `s = η + i t`, `z = w - η - i t`, the
three Beta arguments `1/2 - s`, `1/2 - z`, `s + z = w` have real parts `1/2 - η`,
`1/2 - Re w + η`, `Re w`, all independent of `t`; so `norm_Beta_le` bounds each by a fixed
number.  No Gamma asymptotics involved. -/
theorem norm_Kminus_bdd {η : ℝ} {w : ℂ} (hη : 0 < 1 / 2 - η) (hw : 0 < w.re)
    (hz : 0 < 1 / 2 - w.re + η) :
    ∃ C : ℝ, ∀ t : ℝ,
      ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) (w - (η : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C := by
  refine ⟨(∫ x in (0 : ℝ)..1, x ^ (1 / 2 - η - 1) * (1 - x) ^ (w.re - 1))
        + (∫ x in (0 : ℝ)..1, x ^ (1 / 2 - w.re + η - 1) * (1 - x) ^ (w.re - 1))
        + (∫ x in (0 : ℝ)..1, x ^ (1 / 2 - η - 1) * (1 - x) ^ (1 / 2 - w.re + η - 1)), ?_⟩
  intro t
  have e1 : ((1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I)).re = 1 / 2 - η := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have esum : ((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I) = w := by
    ring
  have e2 : (((η : ℂ) + (t : ℂ) * Complex.I)
      + (w - (η : ℂ) - (t : ℂ) * Complex.I)).re = w.re := by
    rw [esum]
  have e3 : ((1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I)).re
      = 1 / 2 - w.re + η := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    ring
  have h1 : (0 : ℝ) < ((1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I)).re := by
    rw [e1]; exact hη
  have h2 : (0 : ℝ) < ((1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I)).re := by
    rw [e3]; exact hz
  have h3 : (0 : ℝ) < (((η : ℂ) + (t : ℂ) * Complex.I)
      + (w - (η : ℂ) - (t : ℂ) * Complex.I)).re := by
    rw [e2]; exact hw
  have b1 := norm_Beta_le (s := (1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I))
    (t := ((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I)) h1 h3
  have b2 := norm_Beta_le (s := (1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I))
    (t := ((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I)) h2 h3
  have b3 := norm_Beta_le (s := (1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I))
    (t := (1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I)) h1 h2
  rw [e1, e2] at b1
  rw [e3, e2] at b2
  rw [e1, e3] at b3
  unfold Kminus
  have st1 := norm_sub_le
    (Beta ((1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I))
        (((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I))
      + Beta ((1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I))
        (((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I)))
    (Beta ((1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I))
        ((1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I)))
  have st2 := norm_add_le
    (Beta ((1 / 2 : ℂ) - ((η : ℂ) + (t : ℂ) * Complex.I))
        (((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I)))
    (Beta ((1 / 2 : ℂ) - (w - (η : ℂ) - (t : ℂ) * Complex.I))
        (((η : ℂ) + (t : ℂ) * Complex.I) + (w - (η : ℂ) - (t : ℂ) * Complex.I)))
  linarith [st1, st2, b1, b2, b3]

end BandCollapse
