import Paper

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
    · push Not at hneg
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

/-! ## The algebraic core of the equivalence in section 9.7

With `eta = t^2`, the hypothesis `c <= Theta (eta)` is a quadratic condition
in `t^2`; making it explicit is what turns the theorem into an estimate on
the parameter `t = h/G`. -/

/-- **Algebraic form of the hypothesis.**  For `0 < t < 1` and `c > 0`,
`c <= Theta (t^2)` is equivalent to `4 t^2 (1 - t^2) c^2 <= 1`. -/
theorem le_Theta_iff {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t < 1) :
    c ≤ Theta (t ^ 2) ↔ 4 * t ^ 2 * (1 - t ^ 2) * c ^ 2 ≤ 1 := by
  have ht2 : 0 < t ^ 2 := by positivity
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  have hprod : 0 < t ^ 2 * (1 - t ^ 2) := mul_pos ht2 h1mt
  have hs : 0 < Real.sqrt (t ^ 2 * (1 - t ^ 2)) := Real.sqrt_pos.mpr hprod
  have hden : 0 < 2 * Real.sqrt (t ^ 2 * (1 - t ^ 2)) := by linarith
  have hsq : (Real.sqrt (t ^ 2 * (1 - t ^ 2))) ^ 2 = t ^ 2 * (1 - t ^ 2) :=
    Real.sq_sqrt (le_of_lt hprod)
  unfold Theta
  rw [le_div_iff₀ hden]
  have hkey : c * (2 * Real.sqrt (t ^ 2 * (1 - t ^ 2)))
      = 2 * c * Real.sqrt (t ^ 2 * (1 - t ^ 2)) := by ring
  rw [hkey]
  constructor
  · intro h
    have hnn : 0 ≤ 2 * c * Real.sqrt (t ^ 2 * (1 - t ^ 2)) := by positivity
    have hsq2 : (2 * c * Real.sqrt (t ^ 2 * (1 - t ^ 2))) ^ 2
        = 4 * c ^ 2 * (t ^ 2 * (1 - t ^ 2)) := by
      rw [mul_pow, mul_pow, hsq]
      ring
    nlinarith [hsq2, h, hnn]
  · intro h
    have hnn : 0 ≤ 2 * c * Real.sqrt (t ^ 2 * (1 - t ^ 2)) := by positivity
    have hsq2 : (2 * c * Real.sqrt (t ^ 2 * (1 - t ^ 2))) ^ 2
        = 4 * c ^ 2 * (t ^ 2 * (1 - t ^ 2)) := by
      rw [mul_pow, mul_pow, hsq]
      ring
    nlinarith [hsq2, h, hnn]

/-- `1 <= 2/sqrt 3`, so the branch `c <= 1` of the note always has the cap
inactive. -/
lemma one_le_two_div_sqrt_three : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ h3]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- On the admissible window `0 < t <= 1/2`, `Theta (t^2)` is at least `1`.
This is the `c <= 1` half of the equivalence in section 9.7. -/
theorem Theta_ge_one_of_le_half {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    1 ≤ Theta (t ^ 2) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have ht2le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hlt1 : t ^ 2 < 1 := by nlinarith
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  have hprod : 0 < t ^ 2 * (1 - t ^ 2) := mul_pos ht2 h1mt
  have hle : t ^ 2 * (1 - t ^ 2) ≤ 1 / 4 := by nlinarith
  unfold Theta
  have hden : 0 < 2 * Real.sqrt (t ^ 2 * (1 - t ^ 2)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod)
  rw [le_div_iff₀ hden]
  have hsq : (Real.sqrt (t ^ 2 * (1 - t ^ 2))) ^ 2 = t ^ 2 * (1 - t ^ 2) :=
    Real.sq_sqrt (le_of_lt hprod)
  nlinarith [hsq, hle, Real.sqrt_nonneg (t ^ 2 * (1 - t ^ 2))]

/-- **The `c <= 1` case of the equivalence**: for `c <= 1` the hypothesis is
automatic on the admissible window. -/
theorem le_Theta_of_le_one {c t : ℝ} (_hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 < t) (ht : t ≤ 1 / 2) : c ≤ Theta (t ^ 2) :=
  le_trans hc1 (Theta_ge_one_of_le_half ht0 ht)

/-- And on that window `t_max c = 1/2` for `c <= 1`, so the two sides of the
equivalence agree there. -/
theorem tMax_eq_half_of_le_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    tMax c = 1 / 2 :=
  tMax_eq_half hc (le_trans hc1 one_le_two_div_sqrt_three)

/-! ## Completing the equivalence for `c > 1`

For `c > 1` the cap in `t_max` is inactive on `t <= 1/2`, so the equivalence
reduces to `t <= tUncapped c`, which in turn is the quadratic condition
`4 t^2 (1 - t^2) <= c^-2` of `le_Theta_iff`. -/

/-- **Algebraic bridge.**  `4 t^2 (1 - t^2) c^2 <= 1` if and only if
`4 t^2 (1 - t^2) <= c^-2`. -/
theorem quadratic_equiv {c t : ℝ} (hc : 0 < c) :
    4 * t ^ 2 * (1 - t ^ 2) * c ^ 2 ≤ 1 ↔ 4 * t ^ 2 * (1 - t ^ 2) ≤ (c⁻¹) ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hinv : (c⁻¹) ^ 2 = 1 / c ^ 2 := by rw [inv_pow, one_div]
  rw [hinv, le_div_iff₀ hc2]

/-- **The square-root reduction.**  For `c > 1` and `0 < t <= 1/2`,
`t <= tUncapped c` is equivalent to the quadratic condition. -/
theorem tUncapped_ge_iff {c t : ℝ} (hc : 1 < c) (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    t ≤ tUncapped c ↔ 4 * t ^ 2 * (1 - t ^ 2) ≤ (c⁻¹) ^ 2 := by
  have hcpos : 0 < c := by linarith
  have hvpos : 0 < (c⁻¹) ^ 2 := by positivity
  have hvlt : (c⁻¹) ^ 2 < 1 := by
    have h1 : c⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hc)
    have h2 : 0 < c⁻¹ := by positivity
    nlinarith [h1, h2]
  have h1v : 0 < 1 - (c⁻¹) ^ 2 := by linarith
  set s := Real.sqrt (1 - (c⁻¹) ^ 2) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - (c⁻¹) ^ 2 := Real.sq_sqrt (le_of_lt h1v)
  have hs1 : s < 1 := by nlinarith [hs2, hs0]
  have hw0 : 0 ≤ (1 - s) / 2 := by linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have ht2le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have h1mt2 : 0 ≤ 1 - 2 * t ^ 2 := by nlinarith
  have hsqw : (Real.sqrt ((1 - s) / 2)) ^ 2 = (1 - s) / 2 := Real.sq_sqrt hw0
  unfold tUncapped
  constructor
  · intro h
    have ht2w : t ^ 2 ≤ (1 - s) / 2 := by nlinarith [hsqw, Real.sqrt_nonneg ((1 - s) / 2), h, ht0]
    have hsle : s ≤ 1 - 2 * t ^ 2 := by linarith
    have hsq : s ^ 2 ≤ (1 - 2 * t ^ 2) ^ 2 := by nlinarith [hsle, hs0, h1mt2]
    nlinarith [hsq, hs2]
  · intro h
    have hquad : 1 - (c⁻¹) ^ 2 ≤ (1 - 2 * t ^ 2) ^ 2 := by nlinarith [h]
    have hsle : s ≤ 1 - 2 * t ^ 2 := by nlinarith [hquad, hs2, hs0, h1mt2]
    have ht2w : t ^ 2 ≤ (1 - s) / 2 := by linarith
    nlinarith [hsqw, Real.sqrt_nonneg ((1 - s) / 2), ht2w, ht0]

/-- **The equivalence of section 9.7, `c > 1` case.** -/
theorem le_Theta_iff_le_tUncapped {c t : ℝ} (hc : 1 < c) (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) : c ≤ Theta (t ^ 2) ↔ t ≤ tUncapped c := by
  have hcpos : 0 < c := by linarith
  rw [le_Theta_iff hcpos ht0 (by linarith)]
  rw [quadratic_equiv hcpos]
  exact (tUncapped_ge_iff hc ht0 ht).symm

/-- **The mirror bound.**  For `c >= 2/sqrt 3` the uncapped expression is at
most `1/2`, so the cap is inactive there and `t_max c = tUncapped c`. -/
theorem tUncapped_le_half_of_ge {c : ℝ} (h0 : 0 < c) (h2 : 2 / Real.sqrt 3 ≤ c) :
    tUncapped c ≤ 1 / 2 := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hBpos : 0 < 2 / Real.sqrt 3 := by positivity
  have hB2 : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 4 / 3 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← sq]
      exact hsq3
    rw [div_mul_div_comm, h3]
    norm_num
  have hc2ge : 4 / 3 ≤ c * c := by
    have hlt1 : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) ≤ (2 / Real.sqrt 3) * c :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hBpos)
    have hlt2 : (2 / Real.sqrt 3) * c ≤ c * c := by
      have h := mul_le_mul_of_nonneg_right h2 (le_of_lt h0)
      linarith
    linarith
  have hcpos : 0 < c * c := mul_pos h0 h0
  have hinv_le : 1 / (c * c) ≤ 3 / 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4 / 3) hc2ge
    calc 1 / (c * c) ≤ 1 / (4 / 3) := h
      _ = 3 / 4 := by norm_num
  have hcinv : (c⁻¹) ^ 2 = 1 / (c * c) := by
    rw [inv_pow]
    rw [show c ^ 2 = c * c by ring]
    rw [one_div]
  have hkey : 1 / 4 ≤ 1 - (c⁻¹) ^ 2 := by
    rw [hcinv]
    linarith
  have h1m : 0 ≤ 1 - (c⁻¹) ^ 2 := by linarith
  have hs : 1 / 2 ≤ Real.sqrt (1 - (c⁻¹) ^ 2) := by
    have hsq : (Real.sqrt (1 - (c⁻¹) ^ 2)) ^ 2 = 1 - (c⁻¹) ^ 2 :=
      Real.sq_sqrt h1m
    nlinarith [hsq, hkey, Real.sqrt_nonneg (1 - (c⁻¹) ^ 2)]
  have hvpos2 : 0 < (c⁻¹) ^ 2 := by positivity
  have hs1 : Real.sqrt (1 - (c⁻¹) ^ 2) < 1 := by
    have hlt : 1 - (c⁻¹) ^ 2 < 1 := by linarith
    have hsq := Real.sq_sqrt h1m
    nlinarith [hsq, hlt, Real.sqrt_nonneg (1 - (c⁻¹) ^ 2)]
  unfold tUncapped
  have hinner : (1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2 ≤ 1 / 4 := by linarith
  have hnn : 0 ≤ (1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2 := by linarith
  have hsq2 : (Real.sqrt ((1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2)) ^ 2
      = (1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2 := Real.sq_sqrt hnn
  nlinarith [hsq2, hinner,
    Real.sqrt_nonneg ((1 - Real.sqrt (1 - (c⁻¹) ^ 2)) / 2)]

/-- **The equivalence of section 9.7, in full.**  For every `c > 0` and every
admissible `0 < t <= 1/2`, the hypothesis `(S)` at `eta = t^2` holds exactly
when `t <= t_max c`.  This is the statement that makes `h_crit = G t_max(cbar)`
the right constant. -/
theorem le_Theta_iff_le_tMax {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) : c ≤ Theta (t ^ 2) ↔ t ≤ tMax c := by
  have ht2pos : 0 < t ^ 2 := by positivity
  have ht2le : t ^ 2 ≤ 1 / 4 := by nlinarith
  by_cases hcB : c ≤ 2 / Real.sqrt 3
  · have hL : c ≤ Theta (t ^ 2) :=
      le_trans hcB (two_div_sqrt_three_le_Theta ht2pos ht2le)
    have hR : t ≤ tMax c := by
      rw [tMax_eq_half hc hcB]
      exact ht
    exact iff_of_true hL hR
  · push Not at hcB
    have hc1 : 1 < c := lt_of_le_of_lt one_le_two_div_sqrt_three hcB
    have hle : tUncapped c ≤ 1 / 2 := tUncapped_le_half_of_ge hc hcB.le
    have htm : tMax c = tUncapped c := by
      unfold tMax
      exact min_eq_right hle
    rw [htm]
    exact le_Theta_iff_le_tUncapped hc1 ht0 ht


/-- **(S) in attackable form.**  `(S)` at `eta = t^2` holds exactly when the scalar
threshold `t` is at most the explicit `tMax c`.  This is the form in which `(S)` is a
statement one can attack: nothing is left but a scalar inequality in `t`, and `tMax c` is
a closed expression in `c`. -/
theorem IsS_iff_le_tMax {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    IsS c (t ^ 2) ↔ t ≤ tMax c := by
  unfold IsS
  exact le_Theta_iff_le_tMax hc ht0 ht
end BandCollapse
