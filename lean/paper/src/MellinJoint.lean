import MellinDecayTwo

namespace BandCollapse

open MeasureTheory

/-- **`Complex.log` of a positive real is the real logarithm.** -/
theorem log_ofReal_eq {x : ℝ} (hx : 0 < x) :
    Complex.log (x : ℂ) = (Real.log x : ℂ) := by
  apply Complex.ext
  · simp [Complex.log_ofReal_re]
  · rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hx.le]
    simp

/-- **`x^w = exp(log x · w)` for positive real `x`**, the form in which the joint continuity
in `(t, x)` of the kernel `x^(s-1)` becomes visible (exponential of a product of continuous
functions).  Needed for the four-fold exchange, where the first Mellin factor is written as
an `x`-integral and the joint integrand must be measurable. -/
theorem cpow_ofReal_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  have hx0 : (x : ℂ) ≠ 0 := by
    intro h
    exact hx.ne' (by exact_mod_cast h)
  rw [Complex.cpow_def_of_ne_zero hx0]
  rw [log_ofReal_eq hx]

end BandCollapse
