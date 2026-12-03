import Mathlib
import Lemma34Growth
import Lemma34NearSum
import Lemma34FarSum
import Lemma34ZeroTerm
import Lemma34Region

set_option maxHeartbeats 1200000

/-!
# Logarithmic estimates for the zero-series growth bound

These are the quantitative logarithmic comparisons used when the three regions of the
zero series (`|gamma| < T/2`, `T/2 <= |gamma| < 2T`, `|gamma| >= 2T`, `T = |t|+2`) are
summed: the dyadic-index factors and the conductor/logarithms all reduce to the single
quantity `log(N T) * (1 + log T)`.  The final assembly of `zero_sum_growth` uses these
together with `sum_inv_one_add_abs_sub_le`, `sum_far_le` and `norm_Zchi_term_le`.
-/

namespace BandCollapse

open scoped BigOperators

theorem zeroGrowth_log_small_arg {N d T : ℝ} (hN1 : 1 ≤ N) (hT2 : 2 ≤ T)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    Real.log (d * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2)) ≤ 2 * Real.log (N * T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hx1 : (1 : ℝ) ≤ T / 2 := by linarith
  have hpow := pow_dyadicIndex_le hx1
  have hN0 : (0 : ℝ) < N := by linarith
  have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
  have hdpos : (0 : ℝ) < d := by linarith
  have harg0 : (0 : ℝ) < d * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2) := by positivity
  have hle : d * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2) ≤ 2 * (N * T) := by
    have h2 : (2 : ℝ) ^ dyadicIndex (T / 2) + 2 ≤ 2 * T := by nlinarith [hpow]
    nlinarith [hdN, hdpos, hN0, h2]
  have hlogle := Real.log_le_log harg0 hle
  have hsplit : Real.log (2 * (N * T)) = Real.log 2 + Real.log (N * T) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [hsplit] at hlogle
  have hlog2le : Real.log 2 ≤ Real.log (N * T) := by
    refine Real.log_le_log (by norm_num) ?_
    linarith
  linarith

theorem zeroGrowth_log_mid_arg {N d t T : ℝ} (hN1 : 1 ≤ N) (hT2 : 2 ≤ T)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) (htT : |t| ≤ T) :
    Real.log (d * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2)) ≤ 4 * Real.log (N * T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hx1 : (1 : ℝ) ≤ 3 * T := by linarith
  have hpow := pow_dyadicIndex_le hx1
  have hN0 : (0 : ℝ) < N := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have harg0 : (0 : ℝ) < d * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2) := by positivity
  have h7 : |t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2 ≤ 8 * T := by
    nlinarith [hpow, htT, abs_nonneg t]
  have hle : d * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2) ≤ 8 * (N * T) := by
    nlinarith [hdN, hdpos, hN0, h7]
  have hlogle := Real.log_le_log harg0 hle
  have hsplit : Real.log (8 * (N * T)) = Real.log 8 + Real.log (N * T) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [hsplit] at hlogle
  have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
  have hlogNT : Real.log 2 ≤ Real.log (N * T) := by
    refine Real.log_le_log (by norm_num) ?_
    linarith
  have hlog8 : Real.log 8 ≤ 3 * Real.log (N * T) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h8]
    linarith
  linarith

theorem zeroGrowth_log_far {N d t T : ℝ} (hN1 : 1 ≤ N) (hT2 : 2 ≤ T)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) (htT : |t| ≤ T) :
    (1 + Real.log (|t| + 4)) * (1 + Real.log (d * (|t| + 4)))
      ≤ 18 * (Real.log (N * T) * (1 + Real.log T)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have ht4 : |t| + 4 ≤ 3 * T := by nlinarith [htT, abs_nonneg t]
  have ht4pos : (0 : ℝ) < |t| + 4 := by positivity
  have hf1 : (1 + Real.log (|t| + 4)) ≤ 2 * (1 + Real.log T) := by
    have hlogle : Real.log (|t| + 4) ≤ Real.log (3 * T) :=
      Real.log_le_log ht4pos ht4
    have hsplit : Real.log (3 * T) = Real.log 3 + Real.log T := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    rw [hsplit] at hlogle
    have hlog3 : Real.log 3 ≤ 1 + Real.log T := by
      have hlog2le : Real.log 2 ≤ Real.log T := by
        refine Real.log_le_log (by norm_num) ?_
        linarith
      have hlog32 : Real.log 3 ≤ Real.log 2 + 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
        have hsplit : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num)]
        rw [hsplit] at h
        linarith
      linarith
    linarith
  have hf2 : (1 + Real.log (d * (|t| + 4))) ≤ 3 * (1 + Real.log (N * T)) := by
    have hle : d * (|t| + 4) ≤ 3 * (N * T) := by nlinarith [hdN, hN0, hdpos, ht4]
    have harg0 : (0 : ℝ) < d * (|t| + 4) := by positivity
    have hlogle := Real.log_le_log harg0 hle
    have hsplit : Real.log (3 * (N * T)) = Real.log 3 + Real.log (N * T) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    rw [hsplit] at hlogle
    have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
    have hlogNT : Real.log 2 ≤ Real.log (N * T) := by
      refine Real.log_le_log (by norm_num) ?_
      linarith
    have hlog3 : Real.log 3 ≤ 2 * (1 + Real.log (N * T)) := by
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hlogNT0 : (0 : ℝ) ≤ Real.log (N * T) := by
        exact Real.log_nonneg (by linarith)
      linarith
    linarith
  have hlogNT0 : (0 : ℝ) ≤ Real.log (N * T) := Real.log_nonneg (by nlinarith)
  have hlogT0 : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
  have harg1 : (1 : ℝ) ≤ d * (|t| + 4) := by
    have h4 : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
    have h4le : (4 : ℝ) ≤ d * (|t| + 4) := by
      have := mul_le_mul hd1 h4 (by norm_num) (le_of_lt hdpos)
      simpa using this
    linarith
  have hprod1 : (1 + Real.log (|t| + 4)) * (1 + Real.log (d * (|t| + 4)))
      ≤ 2 * (1 + Real.log T) * (3 * (1 + Real.log (N * T))) := by
    have h1 : (0 : ℝ) ≤ 1 + Real.log (d * (|t| + 4)) := by
      have hlog0 : (0 : ℝ) ≤ Real.log (d * (|t| + 4)) := Real.log_nonneg harg1
      linarith
    have h2 : (0 : ℝ) ≤ 2 * (1 + Real.log T) := by
      have hlog0 : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
      linarith
    exact mul_le_mul hf1 hf2 h1 h2
  have hprod2 : (1 + Real.log (N * T)) ≤ 3 * Real.log (N * T) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogNTge : (1 / 2 : ℝ) ≤ Real.log (N * T) := le_trans h2 (by
      have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
      exact Real.log_le_log (by norm_num) hNT2)
    linarith
  have hfinal : 2 * (1 + Real.log T) * (3 * (1 + Real.log (N * T)))
      ≤ 18 * (Real.log (N * T) * (1 + Real.log T)) := by
    have h1 : (1 + Real.log T) * (1 + Real.log (N * T))
        ≤ 3 * (Real.log (N * T) * (1 + Real.log T)) := by
      nlinarith [hprod2, hlogNT0, hlogT0]
    nlinarith [h1, hlogNT0, hlogT0]
  linarith

end BandCollapse