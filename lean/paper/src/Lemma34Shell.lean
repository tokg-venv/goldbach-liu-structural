import Mathlib

/-!
# Dyadic shell index for `1/(1+x)`

Every `x >= 0` has a dyadic shell index `k` with `x < 2^k` and
`1/(1+x) <= 2 * (1/2)^k`.  This is the pointwise ingredient of the dyadic
shell summation in the proof of (3.9): the set of indices in shell `k` has
`x < 2^k`, whose cardinality is controlled by the local zero count.
-/

namespace BandCollapse

theorem exists_pow_two_gt (x : ℝ) : ∃ k : ℕ, x < (2 : ℝ) ^ k := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt x one_lt_two
  exact ⟨r, hr⟩

/-- The least `k` with `x < 2^k`. -/
noncomputable def dyadicIndex (x : ℝ) : ℕ :=
  Nat.find (exists_pow_two_gt x)

theorem dyadicIndex_spec (x : ℝ) : x < (2 : ℝ) ^ dyadicIndex x := by
  unfold dyadicIndex
  exact Nat.find_spec (exists_pow_two_gt x)

theorem dyadicIndex_min (x : ℝ) {k : ℕ} (hk : k < dyadicIndex x) :
    (2 : ℝ) ^ k ≤ x := by
  unfold dyadicIndex at hk
  have hnot : ¬ x < (2 : ℝ) ^ k := Nat.find_min (exists_pow_two_gt x) hk
  linarith

theorem inv_one_add_le_dyadic {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) / (1 + x) ≤ 2 * (1 / 2 : ℝ) ^ dyadicIndex x := by
  set k : ℕ := dyadicIndex x with hkdef
  have hspec : x < (2 : ℝ) ^ k := dyadicIndex_spec x
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]
    simp only [pow_zero, mul_one]
    have h1 : (1 : ℝ) / (1 + x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  · have hlt : k - 1 < k := Nat.sub_one_lt hkpos.ne'
    have hmin : (2 : ℝ) ^ (k - 1) ≤ x :=
      dyadicIndex_min x (by simpa [hkdef] using hlt)
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hle : (1 : ℝ) / (1 + x) ≤ 1 / (2 : ℝ) ^ (k - 1) := by
      refine div_le_div_of_nonneg_left (by norm_num) hpowpos ?_
      linarith
    have hstep : (1 : ℝ) / (2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      have hkS : k = (k - 1) + 1 := by omega
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        conv_lhs => rw [hkS, pow_succ]
      have hhalf : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by
        rw [one_div, inv_pow, one_div]
      rw [hhalf, h2k]
      field_simp
    linarith [hstep]

end BandCollapse