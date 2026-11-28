import Dirichlet3
import Mathlib

/-!
# Log bounds for the derivative series of a Dirichlet series

`log n <= 2 sqrt n`, and the sharper `log n <= (2/d) n^(d/2)`, which makes
`log n * n^(-1-d)` a convergent `p`-series.  Both come from `log x <= x - 1`,
at `x = sqrt n` and `x = n^(d/2)` respectively. -/

open MeasureTheory

namespace BandCollapse

/-- **`log n <= 2 sqrt n`.** -/
theorem log_le_two_sqrt (n : ℕ) : Real.log n ≤ 2 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : (0:ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hpos
    have h := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hpos.le] at h
    nlinarith

/-- **`log n <= (2/d) n^(d/2)`.** -/
theorem log_le_mul_rpow {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Real.log n ≤ (2 / d) * (n : ℝ) ^ (d / 2) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Real.log_zero, Real.zero_rpow (by linarith : d / 2 ≠ 0)]
  · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp : (0:ℝ) < (n : ℝ) ^ (d / 2) := Real.rpow_pos_of_pos hpos _
    have h := Real.log_le_sub_one_of_pos hp
    rw [Real.log_rpow hpos] at h
    have h2 : (0:ℝ) < d / 2 := by linarith
    have h3 : (d / 2) * Real.log n ≤ (n : ℝ) ^ (d / 2) := by linarith
    calc Real.log n = ((d / 2) * Real.log n) / (d / 2) := by field_simp
        _ ≤ (n : ℝ) ^ (d / 2) / (d / 2) := div_le_div_of_nonneg_right h3 h2.le
        _ = (2 / d) * (n : ℝ) ^ (d / 2) := by field_simp

end BandCollapse