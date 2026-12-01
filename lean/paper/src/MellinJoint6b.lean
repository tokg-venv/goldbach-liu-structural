import MellinJoint4

namespace BandCollapse

open MeasureTheory

/-- **General form of the `x`-factor bound: only the real part of the exponent matters.**

For any complex exponent `z` with `z.re = η - 1`,

  ‖x^z Φ(x)‖ ≤ 2 (MΦ max(3^{-(η-1)}, (2/3)^{η-1})) / (1+x²),

which is what the SECOND Mellin factor needs: its exponent is `u + i(β-t) - 1`, whose real
part is `u - 1` regardless of `t`.  (In the first factor the exponent was `η + i t - 1`.) -/
theorem norm_cpow_mul_Phi_le' {Φ : ℝ → ℂ} {MΦ η : ℝ} (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    {z : ℂ} (hz : z.re = η - 1) :
    ∀ x : ℝ, ‖(x : ℂ) ^ z * Φ x‖
      ≤ (2 * (MΦ * max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)))) / (1 + x ^ 2) := by
  have hMΦ0 : (0 : ℝ) ≤ MΦ := le_trans (norm_nonneg _) (hMΦ 0)
  intro x
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  by_cases hzero : Φ x = 0
  · rw [hzero, mul_zero, norm_zero]
    positivity
  · have hxw := hsupp x hzero
    have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hxw.1
    have hxle : x ≤ 2 / 3 := le_of_lt hxw.2
    have hnorm : ‖(x : ℂ) ^ z‖ = x ^ (η - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hz]
    have hmono : x ^ (η - 1) ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) := by
      by_cases hpos : 0 ≤ η - 1
      · refine le_trans ?_ (le_max_right _ _)
        exact Real.rpow_le_rpow hx0.le hxle hpos
      · push Not at hpos
        refine le_trans ?_ (le_max_left _ _)
        exact Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 3) hxw.1.le hpos.le
    rw [norm_mul, hnorm]
    have hm0 : (0 : ℝ) ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) :=
      le_trans (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (η - 1)) (le_max_left _ _)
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
