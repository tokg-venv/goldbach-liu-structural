import Dirichlet3
import Mathlib

/-!
# Log bounds for the derivative series of a Dirichlet series

`log n <= 2 sqrt n`, the sharper `log n <= (2/d) n^(d/2)`, and the resulting
summability of `log n * n^(-1-d)`.  All from `log x <= x - 1`. -/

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

/-- **`log n * n^(-1-d)` is summable.** -/
theorem summable_log_mul_rpow_neg {d : ℝ} (hd : 0 < d) :
    Summable (fun n : ℕ => Real.log n * (n : ℝ) ^ (-(1 + d))) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + d / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hbase.mul_left (2 / d))
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.rpow_nonneg hpos.le _)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero, Real.log_zero, zero_mul]
      rw [Real.zero_rpow (by linarith : -(1 + d / 2) ≠ 0)]
      simp
    · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlog := log_le_mul_rpow hd n
      rw [show (-(1 + d)) = (-(1 + d / 2)) + (-(d / 2)) by ring, Real.rpow_add hpos]
      calc Real.log n * ((n : ℝ) ^ (-(1 + d / 2)) * (n : ℝ) ^ (-(d / 2)))
          ≤ ((2 / d) * (n : ℝ) ^ (d / 2)) *
              ((n : ℝ) ^ (-(1 + d / 2)) * (n : ℝ) ^ (-(d / 2))) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (2 / d) * ((n : ℝ) ^ (-(1 + d / 2)) *
              ((n : ℝ) ^ (d / 2) * (n : ℝ) ^ (-(d / 2)))) := by ring
        _ = (2 / d) * (n : ℝ) ^ (-(1 + d / 2)) := by
            rw [← Real.rpow_add hpos, show d / 2 + -(d / 2) = 0 by ring,
              Real.rpow_zero, mul_one]

end BandCollapse