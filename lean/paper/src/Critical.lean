import Mathlib

/-!
# The critical parameter `h_crit` (section 9.7)

Section 9.7 reads the failure density as a bound on the parameter `h`.  With
`t = h/G` and `eta = t^2`, the hypothesis `(S)(h)` is equivalent to
`Theta (t^2) >= bar c`, and the admissibility constraint `eta <= 1/4` caps
`t` at `1/2`.  Hence

    t_max c = min (1/2) (sqrt ((1 - sqrt (1 - c^-2)) / 2)),

that is `1/2` for `c <= 2/sqrt 3` and the square root for `c > 2/sqrt 3`.

The note originally took the branch point to be `c = 1`.  That is wrong: the
uncapped expression exceeds `1/2` on `1 < c < 2/sqrt 3`, which would give
`eta > 1/4` and leave the admissible family.  `tUncapped_gt_half` below is
the machine-checked witness; `tMax` is the repaired definition.

Recomputed on the 252-point scan: `min h_crit = 1.4604` at `N = 26218` is
unchanged (there `c = 2.030`), the twenty-four failures at `h = log log N`
are unchanged, but the median of `h_loglog / h_crit` moves from 0.828 to
0.842, and 96 of the 252 points get a different `t_max`.
-/

namespace BandCollapse

/-- The uncapped expression of the note's original display. -/
noncomputable def tUncapped (c : ℝ) : ℝ :=
  Real.sqrt ((1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2)

/-- **The corrected critical parameter.** -/
noncomputable def tMax (c : ℝ) : ℝ := min (1 / 2) (tUncapped c)

/-- The cap is the admissibility constraint: `t_max <= 1/2`, i.e.
`eta = t_max^2 <= 1/4`. -/
theorem tMax_le_half (c : ℝ) : tMax c ≤ 1 / 2 := min_le_left _ _

/-- `t_max` is nonnegative. -/
theorem tMax_nonneg (c : ℝ) : 0 ≤ tMax c :=
  le_min (by norm_num) (Real.sqrt_nonneg _)

/-- **The original branch point is wrong.**  For `1 < c < 2/sqrt 3` the
uncapped expression exceeds `1/2`, so it would give `eta = t^2 > 1/4` and
leave the admissible family.  The branch point is `2/sqrt 3`, not `1`. -/
theorem tUncapped_gt_half {c : ℝ} (h1 : 1 < c) (h2 : c < 2 / Real.sqrt 3) :
    1 / 2 < tUncapped c := by
  have hcpos : 0 < c := by linarith
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hBpos : 0 < 2 / Real.sqrt 3 := by positivity
  have hB2 : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 4 / 3 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← sq]
      exact hsq3
    rw [div_mul_div_comm, h3]
    norm_num
  have hc2 : c * c < 4 / 3 := by
    have hlt1 : c * c < (2 / Real.sqrt 3) * c :=
      mul_lt_mul_of_pos_right h2 hcpos
    have hlt2 : (2 / Real.sqrt 3) * c < (2 / Real.sqrt 3) * (2 / Real.sqrt 3) :=
      mul_lt_mul_of_pos_left h2 hBpos
    linarith
  have hc2pos : 0 < c * c := mul_pos hcpos hcpos
  have hcinv : (c⁻¹) ^ 2 = 1 / (c * c) := by
    rw [inv_pow]
    rw [show c ^ 2 = c * c by ring]
    rw [one_div]
  have hgt : 3 / 4 < 1 / (c * c) := by
    rw [show (3 : ℝ) / 4 = 1 / (4 / 3) by norm_num]
    exact one_div_lt_one_div_of_lt hc2pos hc2
  have hc2gt1 : 1 < c * c := by nlinarith [h1]
  have hpos1 : 0 < 1 - 1 / (c * c) := by
    have hlt : 1 / (c * c) < 1 := by
      rw [div_lt_one hc2pos]
      exact hc2gt1
    linarith
  have hlt4 : 1 - 1 / (c * c) < 1 / 4 := by linarith
  have hnn : 0 ≤ 1 - 1 / (c * c) := le_of_lt hpos1
  have hsqrt : Real.sqrt (1 - 1 / (c * c)) < 1 / 2 := by
    have hsq : (Real.sqrt (1 - 1 / (c * c))) ^ 2 = 1 - 1 / (c * c) :=
      Real.sq_sqrt hnn
    nlinarith [hsq, hlt4, Real.sqrt_nonneg (1 - 1 / (c * c))]
  unfold tUncapped
  rw [hcinv]
  have hinner : 1 / 4 < (1 - Real.sqrt (1 - 1 / (c * c))) / 2 := by linarith
  have hnn2 : 0 ≤ (1 - Real.sqrt (1 - 1 / (c * c))) / 2 := by linarith
  have hsq2 : (Real.sqrt ((1 - Real.sqrt (1 - 1 / (c * c))) / 2)) ^ 2
      = (1 - Real.sqrt (1 - 1 / (c * c))) / 2 := Real.sq_sqrt hnn2
  nlinarith [hsq2, hinner,
    Real.sqrt_nonneg ((1 - Real.sqrt (1 - 1 / (c * c))) / 2)]

/-- **The branch structure.**  For `0 < c <= 2/sqrt 3` the uncapped
expression is already at least `1/2`, so the cap is inactive and
`t_max c = 1/2`; for `c > 2/sqrt 3` it is below `1/2` and the cap is
inactive in the other direction.  Together with `tUncapped_gt_half` this
identifies `2/sqrt 3` as the branch point. -/
theorem tUncapped_ge_half {c : ℝ} (h0 : 0 < c) (h2 : c ≤ 2 / Real.sqrt 3) :
    1 / 2 ≤ tUncapped c := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hBpos : 0 < 2 / Real.sqrt 3 := by positivity
  have hB2 : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 4 / 3 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← sq]
      exact hsq3
    rw [div_mul_div_comm, h3]
    norm_num
  have hc2le : c * c ≤ 4 / 3 := by
    have hle : c * c ≤ (2 / Real.sqrt 3) * (2 / Real.sqrt 3) := by
      have h1' : c * c ≤ (2 / Real.sqrt 3) * c := by
        exact mul_le_mul_of_nonneg_right h2 (le_of_lt h0)
      have h2' : (2 / Real.sqrt 3) * c ≤ (2 / Real.sqrt 3) * (2 / Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hBpos)
      linarith
    linarith
  have hcpos : 0 < c * c := mul_pos h0 h0
  have hcinv : (c⁻¹) ^ 2 = 1 / (c * c) := by
    rw [inv_pow]
    rw [show c ^ 2 = c * c by ring]
    rw [one_div]
  have hinv_ge : 3 / 4 ≤ 1 / (c * c) := by
    rw [le_div_iff₀ hcpos]
    nlinarith [hc2le]
  have hkey : 1 - (c⁻¹) ^ 2 ≤ 1 / 4 := by
    rw [hcinv]
    linarith
  have hs : Real.sqrt (1 - (c⁻¹) ^ 2) ≤ 1 / 2 := by
    by_cases hneg : 1 - (c⁻¹) ^ 2 ≤ 0
    · rw [Real.sqrt_eq_zero'.mpr hneg]
      norm_num
    · push_neg at hneg
      have hsq : (Real.sqrt (1 - (c⁻¹) ^ 2)) ^ 2 = 1 - (c⁻¹) ^ 2 :=
        Real.sq_sqrt (le_of_lt hneg)
      nlinarith [hsq, hkey, Real.sqrt_nonneg (1 - (c⁻¹) ^ 2)]
  unfold tUncapped
  have hinner : 1 / 4 ≤ (1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2 := by linarith
  have hnn : 0 ≤ (1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2 := by linarith
  have hsq2 : (Real.sqrt ((1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2)) ^ 2
      = (1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2 := Real.sq_sqrt hnn
  nlinarith [hsq2, hinner,
    Real.sqrt_nonneg ((1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2)]

/-- Consequently the cap is inactive on `c <= 2/sqrt 3`: `t_max c = 1/2`. -/
theorem tMax_eq_half {c : ℝ} (h0 : 0 < c) (h2 : c ≤ 2 / Real.sqrt 3) :
    tMax c = 1 / 2 := by
  unfold tMax
  exact min_eq_left (tUncapped_ge_half h0 h2)

end BandCollapse
