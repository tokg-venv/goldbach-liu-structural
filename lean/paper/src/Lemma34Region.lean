import Mathlib
import Lemma34Shell

/-!
# Elementary region factors for the zero-series bound

The three regions of the zero-series estimate need the pointwise factors

* `|gamma| < T/2`  =>  `T <= 4(1+|t-gamma|)`,
* `T/2 <= |gamma|` =>  `T <= 2(1+|gamma|)`,
* `2T <= |gamma|`  =>  `T/((1+|t-gamma|)(1+|gamma|)) <= 2T/gamma^2`,

with `T = |t|+2`, together with the dyadic-index estimates
`2^(dyadicIndex x) <= 2x` and `dyadicIndex x + 1 = O(1+log x)`.
-/

namespace BandCollapse

theorem small_factor {t γ : ℝ} (hγ : |γ| < (|t| + 2) / 2) :
    |t| + 2 ≤ 4 * (1 + |t - γ|) := by
  set T : ℝ := |t| + 2 with hTdef
  have hT2 : 2 ≤ T := by rw [hTdef]; have := abs_nonneg t; linarith
  have hd : (0 : ℝ) ≤ |t - γ| := abs_nonneg _
  by_cases hT4 : T ≤ 4
  · linarith
  · push Not at hT4
    have h1 : |t| ≤ |t - γ| + |γ| := by
      have h := abs_add_le (t - γ) γ
      simpa [sub_add_cancel] using h
    have htT : |t| = T - 2 := by rw [hTdef]; ring
    have h2 : |γ| < T / 2 := hγ
    linarith

theorem mid_factor {t γ : ℝ} (hγ : (|t| + 2) / 2 ≤ |γ|) :
    |t| + 2 ≤ 2 * (1 + |γ|) := by
  have h1 : (0 : ℝ) ≤ |t| + 2 := by positivity
  have h2 : (0 : ℝ) ≤ |γ| := abs_nonneg _
  linarith

theorem far_factor {t γ : ℝ} (hγ : γ ≠ 0)
    (h : 2 * (|t| + 2) ≤ |γ|) :
    (|t| + 2) / ((1 + |t - γ|) * (1 + |γ|)) ≤ 2 * ((|t| + 2) / γ ^ 2) := by
  set T : ℝ := |t| + 2 with hTdef
  have hT2 : 2 ≤ T := by rw [hTdef]; have := abs_nonneg t; linarith
  have hγ0 : (0 : ℝ) ≤ |γ| := abs_nonneg _
  have hγpos : (0 : ℝ) < |γ| := abs_pos.mpr hγ
  have hd : |γ| / 2 ≤ |t - γ| := by
    have h1 : |t - γ| ≥ |γ| - |t| := by
      have := abs_sub_abs_le_abs_sub γ t
      have h2 : |γ - t| = |t - γ| := abs_sub_comm _ _
      linarith [neg_abs_le (γ - t), le_abs_self (γ - t)]
    have htT : |t| = T - 2 := by rw [hTdef]; ring
    linarith
  have hden : T * (γ ^ 2) ≤ 2 * T * ((1 + |t - γ|) * (1 + |γ|)) := by
    have hsq : γ ^ 2 = |γ| ^ 2 := by rw [sq_abs]
    have h1 : (1 + |t - γ|) * (1 + |γ|) ≥ (|γ| / 2) * |γ| := by
      have h2 : (1 : ℝ) ≤ 1 + |t - γ| := by linarith
      have h3 : (1 : ℝ) ≤ 1 + |γ| := by linarith
      have h4 : (1 : ℝ) ≤ |γ| := by
        have : 0 < |γ| := hγpos
        linarith
      nlinarith [hd, h2, h3, h4, hγ0]
    rw [hsq]
    nlinarith [h1, hγ0, hγpos]
  have hdenpos : (0 : ℝ) < (1 + |t - γ|) * (1 + |γ|) := by positivity
  have hsqpos : (0 : ℝ) < γ ^ 2 := by
    have := abs_pos.mpr hγ
    nlinarith [sq_abs γ]
  have hTpos : (0 : ℝ) < T := by linarith
  rw [show 2 * (T / γ ^ 2) = (2 * T) / γ ^ 2 by ring]
  rw [div_le_div_iff₀ hdenpos hsqpos]
  nlinarith [hden, hTpos]

theorem pow_dyadicIndex_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ dyadicIndex x ≤ 2 * x := by
  rcases Nat.eq_zero_or_pos (dyadicIndex x) with hk0 | hkpos
  · rw [hk0]
    norm_num
    linarith
  · have hlt : dyadicIndex x - 1 < dyadicIndex x := by omega
    have hmin : (2 : ℝ) ^ (dyadicIndex x - 1) ≤ x := dyadicIndex_min x hlt
    have hkS : dyadicIndex x = dyadicIndex x - 1 + 1 := by omega
    have hpow : (2 : ℝ) ^ dyadicIndex x = (2 : ℝ) ^ (dyadicIndex x - 1) * 2 := by
      conv_lhs => rw [hkS, pow_succ]
    rw [hpow]
    linarith

theorem dyadicIndex_le_log {x : ℝ} (hx : 1 ≤ x) :
    ((dyadicIndex x : ℝ) + 1) ≤ 16 * (1 + Real.log (x + 2)) := by
  have hx2 : (0 : ℝ) < x + 2 := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogx : (0 : ℝ) ≤ Real.log (x + 2) := by
    refine Real.log_nonneg ?_
    linarith
  rcases Nat.eq_zero_or_pos (dyadicIndex x) with hk0 | hkpos
  · rw [hk0]
    push_cast
    nlinarith [hlogx]
  · have hlt : dyadicIndex x - 1 < dyadicIndex x := by omega
    have hmin : (2 : ℝ) ^ (dyadicIndex x - 1) ≤ x := dyadicIndex_min x hlt
    have hlogle : Real.log ((2 : ℝ) ^ (dyadicIndex x - 1)) ≤ Real.log (x + 2) := by
      refine Real.log_le_log (by positivity) ?_
      linarith
    rw [Real.log_pow] at hlogle
    have hcast : ((dyadicIndex x - 1 : ℕ) : ℝ) = (dyadicIndex x : ℝ) - 1 := by
      have h1 : 1 ≤ dyadicIndex x := hkpos
      push_cast [Nat.cast_sub h1]
      ring
    rw [hcast] at hlogle
    have hstep : ((dyadicIndex x : ℝ) - 1) ≤ 2 * Real.log (x + 2) := by
      have := hlogle
      nlinarith [hlog2ge]
    nlinarith [hstep, hlogx]

end BandCollapse