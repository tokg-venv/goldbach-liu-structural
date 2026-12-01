import MellinJoint3

namespace BandCollapse

open MeasureTheory

/-- **The `x`-part of the (7.8) joint integrand is bounded by `2 M Cx/(1+x²)`.**

On the window `[1/3, 2/3]` the factor `x^(Re s - 1) = x^(η-1)` is bounded by the larger of its
two endpoint values (the map `x ↦ x^(η-1)` is monotone, up or down according to the sign of
`η-1`), and off the window `Φ` vanishes.  The weight `1/(1+x²)` is integrable against the
half-line; the factor 2 makes it dominate the constant `1` on the window, since `x² ≤ 4/9`
there. -/
theorem norm_cpow_mul_Phi_le {Φ : ℝ → ℂ} {MΦ η : ℝ} (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    ∀ (t x : ℝ), ‖(x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x‖
      ≤ (2 * (MΦ * max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)))) / (1 + x ^ 2) := by
  have hMΦ0 : (0 : ℝ) ≤ MΦ := le_trans (norm_nonneg _) (hMΦ 0)
  intro t x
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  by_cases hzero : Φ x = 0
  · rw [hzero, mul_zero, norm_zero]
    positivity
  · have hxw := hsupp x hzero
    have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hxw.1
    have hxle : x ≤ 2 / 3 := le_of_lt hxw.2
    have hre : (((η : ℂ) + (t : ℂ) * Complex.I) - 1).re = η - 1 := by
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    have hnorm : ‖(x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1)‖ = x ^ (η - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
    have hmono : x ^ (η - 1) ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) := by
      by_cases hpos : 0 ≤ η - 1
      · refine le_trans ?_ (le_max_right _ _)
        exact Real.rpow_le_rpow hx0.le hxle hpos
      · push Not at hpos
        refine le_trans ?_ (le_max_left _ _)
        exact Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 3) hxw.1.le hpos.le
    rw [norm_mul, hnorm]
    have hm0 : (0 : ℝ) ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    have hstep : x ^ (η - 1) * ‖Φ x‖
        ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) * MΦ := by
      calc x ^ (η - 1) * ‖Φ x‖
          ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) * ‖Φ x‖ := by
            exact mul_le_mul_of_nonneg_right hmono (norm_nonneg _)
        _ ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) * MΦ := by
            exact mul_le_mul_of_nonneg_left (hMΦ x) hm0
    refine le_trans hstep ?_
    rw [le_div_iff₀ hden]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hxw.1, hxle]
    have hk : (0 : ℝ) ≤ MΦ * max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) :=
      mul_nonneg hMΦ0 hm0
    have hfac : (1 : ℝ) + x ^ 2 ≤ 2 := by linarith
    nlinarith [hk, hfac]

end BandCollapse
