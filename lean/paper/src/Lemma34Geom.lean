import Mathlib

/-!
# Geometric tail sums for the far-region estimate in (3.9)

The far zeros `|gamma| >= 2T` are grouped into dyadic shells.  The weights are
`T/gamma^2 <= 4T 4^{-k}`, and the counts grow like `2^k log(2^k)`, so the shells
behave like `2^{-k}(log d + k)`.  Since `k <= (J0+1) 2^(k-J0)` for `k >= J0`, the
tail is controlled by the plain geometric series `sum 2^{-m} <= 2`.  This file records
the required elementary estimates.
-/

namespace BandCollapse

open scoped BigOperators

theorem geom_range_le_two (N : ℕ) :
    (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m) ≤ 2 := by
  have h : (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m) ≤ 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : 2 - 2 * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n
          = 2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        ring
      linarith
  have h2 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

theorem sum_pow_halves_le_two (M : Finset ℕ) :
    (∑ m ∈ M, (1 / 2 : ℝ) ^ m) ≤ 2 := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp
  · set N : ℕ := M.sup id + 1 with hNdef
    have hsub : M ⊆ Finset.range N := by
      intro m hm
      rw [Finset.mem_range, hNdef]
      have hle : m ≤ M.sup id := Finset.le_sup (f := id) hm
      omega
    calc (∑ m ∈ M, (1 / 2 : ℝ) ^ m)
        ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro x hx _
          positivity
      _ ≤ 2 := geom_range_le_two N

theorem sum_pow_halves_shift_le (J0 : ℕ) (M : Finset ℕ) :
    (∑ m ∈ M, (1 / 2 : ℝ) ^ (J0 + m)) ≤ 2 * (1 / 2 : ℝ) ^ J0 := by
  have h : (∑ m ∈ M, (1 / 2 : ℝ) ^ (J0 + m))
      = (1 / 2 : ℝ) ^ J0 * ∑ m ∈ M, (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [pow_add]
  rw [h]
  calc (1 / 2 : ℝ) ^ J0 * (∑ m ∈ M, (1 / 2 : ℝ) ^ m)
      ≤ (1 / 2 : ℝ) ^ J0 * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_pow_halves_le_two M)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J0)
    _ = 2 * (1 / 2 : ℝ) ^ J0 := by ring

theorem succ_add_cast_le_mul_pow_two (J0 m : ℕ) :
    ((J0 + 1 + m : ℕ) : ℝ) ≤ ((J0 : ℝ) + 1) * (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hstep : ((J0 + 1 + (k + 1) : ℕ) : ℝ)
        ≤ ((J0 + 1 + k : ℕ) : ℝ) + 1 := by
      push_cast
      ring_nf
      norm_num
    have hmul : ((J0 : ℝ) + 1) * (2 : ℝ) ^ (k + 1)
        = ((J0 : ℝ) + 1) * (2 : ℝ) ^ k * 2 := by
      rw [pow_succ]
      ring
    have hpos : (1 : ℝ) ≤ ((J0 : ℝ) + 1) * (2 : ℝ) ^ k := by
      have hJ : (1 : ℝ) ≤ (J0 : ℝ) + 1 := by
        have h0 : (0 : ℝ) ≤ (J0 : ℝ) := by positivity
        linarith
      nlinarith
    rw [hmul]
    linarith [ih, hstep, hpos]

theorem succ_cast_mul_pow_halves_le (J0 m : ℕ) :
    ((J0 + 1 + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (J0 + m)
      ≤ ((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0 := by
  have h1 : ((J0 + 1 + m : ℕ) : ℝ) ≤ ((J0 : ℝ) + 1) * (2 : ℝ) ^ m :=
    succ_add_cast_le_mul_pow_two J0 m
  have h2 : (1 / 2 : ℝ) ^ (J0 + m) = (1 / 2 : ℝ) ^ J0 * (1 / 2 : ℝ) ^ m := by
    rw [pow_add]
  have h3 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J0 + m) := by positivity
  calc ((J0 + 1 + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (J0 + m)
      ≤ (((J0 : ℝ) + 1) * (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (J0 + m) := by
        exact mul_le_mul_of_nonneg_right h1 hpos
    _ = ((J0 : ℝ) + 1) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ J0 := by
        rw [h2]
        ring
    _ = ((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0 := by
        rw [h3]
        ring

end BandCollapse