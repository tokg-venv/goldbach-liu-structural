import MellinModel3

namespace BandCollapse

open MeasureTheory

/-- **The inner substitution `y -> r - y`** in the Beta integral of (7.7):

  ∫_0^r y^(w-1) phi(r-y) dy = ∫_0^r (r-u)^(w-1) phi(u) du.

With `phi(u) = u^(-1/2) Phi(u)` and the Mellin inversion of `Phi`, the right-hand side becomes
the (7.7) integral ∫_0^r u^(-1/2-s) (r-u)^(w-1) du, whose value is `beta_77_first`. -/
theorem inner_subst {φ : ℝ → ℝ} {w : ℂ} {r : ℝ} :
    (∫ y in (0 : ℝ)..r, (y : ℂ) ^ (w - 1) * (φ (r - y) : ℂ))
      = ∫ u in (0 : ℝ)..r, ((r - u : ℝ) : ℂ) ^ (w - 1) * (φ u : ℂ) := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => ((r - u : ℝ) : ℂ) ^ (w - 1) * (φ u : ℂ)) (d := r)
    (a := (0 : ℝ)) (b := r)
  simpa only [sub_self, sub_zero, show ∀ y : ℝ, r - (r - y) = y by intro y; ring] using h

/-- **Combining the half-density with the Beta exponent.**  For `r > 0`,

  r^(-1/2) · r^(w-1/2-s) = r^(w-1-s),

which is what turns `phi(r) = r^(-1/2) Phi(r)` times the Beta output
`r^(w-1/2-s) B(1/2-s,w)` into the `Phi(r) r^(w-1-s)` of `mellin Phi (w-s)`. -/
theorem cpow_halves {r : ℝ} (hr : 0 < r) (s w : ℂ) :
    ((Real.sqrt r : ℝ) : ℂ)⁻¹ * (r : ℂ) ^ (w - 1 / 2 - s) = (r : ℂ) ^ (w - 1 - s) := by
  have hr0 : (r : ℂ) ≠ 0 := by
    intro h
    have : r = 0 := by exact_mod_cast h
    linarith
  have hsqrt : ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    exact Complex.ofReal_cpow hr.le (1 / 2)
  rw [hsqrt, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hr0]
  congr 1
  push_cast
  ring

end BandCollapse
