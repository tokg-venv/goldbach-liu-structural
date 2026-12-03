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

/-! ## The `g_χ` shift

Now `h` in the shift lemma is replaced by `g_χ · h`.  Two inputs are consumed:
the growth estimate (3.9), `‖g_χ(σ+it)‖ ≤ C_I log(N(|t|+2))(1+log(|t|+2))`, and a
quartic decay of the test function, `‖h(σ+it)‖ ≤ C_h(1+|t|)^{-4}`.  Their product
is `O((1+|t|)^{-2})`, which is exactly what `mellin_vertical_shift` needs.

The GRH input is isolated in `hgchi_hol`: `g_χ = L'/L(1/2+s)` holomorphic on
`Re s > 0`.  This is the step that lets the Dirichlet series be used at all.
-/

/-- `log(N(|t|+2)) (1 + log(|t|+2)) ≤ 6N(1+|t|)²`. -/
lemma log_growth_le_quad {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
      ≤ 6 * (N : ℝ) * (1 + |t|) ^ 2 := by
  have hT1 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNT : (0 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by positivity
  have hNT1 : (1 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by nlinarith
  have hlog1 : Real.log ((N : ℝ) * (|t| + 2)) ≤ (N : ℝ) * (|t| + 2) :=
    Real.log_le_self hNT
  have hlog2 : Real.log (|t| + 2) ≤ |t| + 2 := Real.log_le_self (by positivity)
  have hpos1 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := Real.log_nonneg hNT1
  have hpos2 : (0 : ℝ) ≤ 1 + Real.log (|t| + 2) := by
    have : (0 : ℝ) ≤ Real.log (|t| + 2) := Real.log_nonneg hT1
    linarith
  have hstep : Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
      ≤ ((N : ℝ) * (|t| + 2)) * (1 + (|t| + 2)) :=
    mul_le_mul hlog1 (by linarith) hpos2 hNT
  have hprod : (|t| + 2) * (1 + (|t| + 2)) ≤ 6 * (1 + |t|) ^ 2 := by
    nlinarith [abs_nonneg t, sq_abs t]
  have hNn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h2 : (N : ℝ) * ((|t| + 2) * (1 + (|t| + 2)))
      ≤ (N : ℝ) * (6 * (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left hprod hNn
  nlinarith [hstep, h2]

/-- The positivity of the growth factor, used to multiply two bounds. -/
lemma log_growth_nonneg {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (0 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
  have hT1 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNT1 : (1 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by nlinarith
  have h1 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := Real.log_nonneg hNT1
  have h2 : (0 : ℝ) ≤ 1 + Real.log (|t| + 2) := by
    have : (0 : ℝ) ≤ Real.log (|t| + 2) := Real.log_nonneg hT1
    linarith
  exact mul_nonneg h1 h2

set_option maxHeartbeats 1000000 in
/-- **The `g_χ` contour shift.**  For `0 < a ≤ b`, `g_χ` holomorphic on `Re s > 0`
with the growth (3.9) on the strip, and `h` holomorphic with quartic decay,

  `∫_t n^{-(a+it)} g_χ h/(1+a+it) = ∫_t n^{-(b+it)} g_χ h/(1+b+it)`.

This is the step that moves the Dirichlet series of `g_χ` from `Re s > 1/2`,
where it converges, back to the contour. -/
theorem gchi_mellin_shift {N : ℕ} [NeZero N] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N)
    {a b C_I C_h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hCI : 0 ≤ C_I) (hCh : 0 ≤ C_h)
    (hgchi_hol : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    {h : ℂ → ℂ} (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hdecay : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ t : ℝ, (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
        * (gchi N χ ((a : ℂ) + (t : ℂ) * Complex.I) * h ((a : ℂ) + (t : ℂ) * Complex.I))
        / (1 + (a : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t : ℝ, (n : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))
        * (gchi N χ ((b : ℂ) + (t : ℂ) * Complex.I) * h ((b : ℂ) + (t : ℂ) * Complex.I))
        / (1 + (b : ℂ) + (t : ℂ) * Complex.I) := by
  have hdecay' : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖(gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * h ((σ : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (6 * (N : ℝ) * C_I * C_h) / (1 + |t|) ^ 2 := by
    intro σ hσ t ht
    have hσpos : 0 < σ := lt_of_lt_of_le ha hσ.1
    have hden : (1 : ℝ) ≤ ‖1 + ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have hre : (1 + ((σ : ℂ) + (t : ℂ) * Complex.I)).re = 1 + σ := by simp
      have h1 : |1 + σ| ≤ ‖1 + ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have := Complex.abs_re_le_norm (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))
        rwa [hre] at this
      have h2 : (1 : ℝ) ≤ |1 + σ| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    have hg := hgrowth σ hσ t
    have hh := hdecay σ hσ t ht
    have hgnn : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
      log_growth_nonneg hN t
    have hmul : ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        * ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
          * (C_h / (1 + |t|) ^ 4) := by
      refine mul_le_mul hg hh (norm_nonneg _) ?_
      simpa [mul_assoc] using mul_nonneg hCI hgnn
    have hbound := log_growth_le_quad hN t
    have hpos4 : (0 : ℝ) < (1 + |t|) ^ 4 := by positivity
    have hCnn : (0 : ℝ) ≤ C_I := hCI
    have hfinal : (C_I * (6 * (N : ℝ) * (1 + |t|) ^ 2)) * (C_h / (1 + |t|) ^ 4)
        = (6 * (N : ℝ) * C_I * C_h) / (1 + |t|) ^ 2 := by
      field_simp
    calc ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        = ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          * ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
      _ ≤ (C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
          * (C_h / (1 + |t|) ^ 4) := hmul
      _ ≤ (C_I * (6 * (N : ℝ) * (1 + |t|) ^ 2)) * (C_h / (1 + |t|) ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbound hCI
      _ = (6 * (N : ℝ) * C_I * C_h) / (1 + |t|) ^ 2 := hfinal
  have hC : (0 : ℝ) ≤ 6 * (N : ℝ) * C_I * C_h := by positivity
  simpa [Pi.mul_apply] using mellin_vertical_shift ha hab hC (hgchi_hol.mul hhol) hdecay' hn

end BandCollapse
