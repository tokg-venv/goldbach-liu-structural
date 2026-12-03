import ContourShiftMellin
import ContourIntegrable
import LogDerivEuler
import Mathlib

/-!
# The Euler expansion of the contour functional

This is the second half of the "contour shift" layer of Theorem 3.1.  Once the
line has been moved to `Re s = c > 1/2`, the logarithmic derivative
`g_χ = L'/L(1/2+s)` is given by its Dirichlet series,

  `g_χ(s) = -∑_n Λ(n) χ(n) n^{-(1/2+s)}`   (`gchi_eq_neg_tsum`),

and the contour functional becomes the corresponding sum of Mellin transforms:

  `∫_{(c)} g_χ(s) h(s)/(1+s) ds
     = -∑_n Λ(n) χ(n) ∫_{(c)} n^{-(1/2+s)} h(s)/(1+s) ds`.

The interchange is legitimate because `c > 1/2` makes the Dirichlet series
absolutely convergent, and `h` decays quadratically.

Nothing here assumes GRH; GRH enters only in the preceding step, which allows
`g_χ` to be meromorphic/holomorphic on the strip so that the contour can be
moved to `Re s = c`.
-/

open MeasureTheory
open scoped Topology

namespace BandCollapse

/-- **Integrability of the weighted kernel.**  If `h` is continuous and decays
like `(1+|t|)^{-2}` on the line `Re s = σ`, then `h(σ+it)/(1+σ+it)` is
integrable in `t`. -/
lemma integrable_kernel_line {h : ℂ → ℂ} {σ C : ℝ} (hσ : 0 ≤ σ)
    (hcont : Continuous h)
    (hdecay : ∀ t : ℝ, ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2) :
    Integrable (fun t : ℝ =>
      h ((σ : ℂ) + (t : ℂ) * Complex.I) / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)) := by
  refine Integrable.mono' (integrable_inv_one_add_abs_sq.const_mul C) ?_ ?_
  · have h1 : Continuous (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      hcont.comp (by fun_prop)
    have h2 : Continuous (fun t : ℝ => 1 + (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    have hne : ∀ t : ℝ, 1 + (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro t h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    exact Continuous.aestronglyMeasurable (h1.div h2 hne)
  · filter_upwards with t
    rw [norm_div]
    have hden' : (1 : ℝ) ≤ ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre : (1 + (σ : ℂ) + (t : ℂ) * Complex.I).re = 1 + σ := by simp
      have h1 : |1 + σ| ≤ ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm (1 + (σ : ℂ) + (t : ℂ) * Complex.I)
        rwa [hre] at this
      have h2 : (1 : ℝ) ≤ |1 + σ| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    have hstep : ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        / ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖)]
      nlinarith [norm_nonneg (h ((σ : ℂ) + (t : ℂ) * Complex.I))]
    calc ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          / ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := hstep
      _ ≤ C / (1 + |t|) ^ 2 := hdecay t
      _ = C * ((1 + |t|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]

end BandCollapse
