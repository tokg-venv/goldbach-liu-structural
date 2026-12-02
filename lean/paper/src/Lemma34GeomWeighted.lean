import Mathlib
import Lemma34Geom

/-!
# Weighted geometric tails for the far-region shells

The far-region shell `j` contributes roughly `(j+1) 2^{-j}`; shifting `j = J0 + m`
reduces the tail to `sum 2^{-m}` and `sum m 2^{-m}`, both bounded by a constant.
-/

namespace BandCollapse

open scoped BigOperators

theorem geom_range_mul_le_four (N : ℕ) :
    (∑ m ∈ Finset.range N, (m : ℝ) * (1 / 2 : ℝ) ^ m) ≤ 4 := by
  have h : (∑ m ∈ Finset.range N, (m : ℝ) * (1 / 2 : ℝ) ^ m)
      ≤ 4 - (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : (4 - (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n)
          + (n : ℝ) * (1 / 2 : ℝ) ^ n
          ≤ 4 - (2 * (((n + 1 : ℕ) : ℝ)) + 4) * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        push_cast
        have hx : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        nlinarith [hx]
      linarith [ih, hstep]
  have h2 : (0 : ℝ) ≤ (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

theorem sum_mul_pow_halves_le_four (M : Finset ℕ) :
    (∑ m ∈ M, (m : ℝ) * (1 / 2 : ℝ) ^ m) ≤ 4 := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp
  · set N : ℕ := M.sup id + 1 with hNdef
    have hsub : M ⊆ Finset.range N := by
      intro m hm
      rw [Finset.mem_range, hNdef]
      have hle : m ≤ M.sup id := Finset.le_sup (f := id) hm
      omega
    calc (∑ m ∈ M, (m : ℝ) * (1 / 2 : ℝ) ^ m)
        ≤ ∑ m ∈ Finset.range N, (m : ℝ) * (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro x hx _
          positivity
      _ ≤ 4 := geom_range_mul_le_four N

theorem sum_shift_eq (J0 : ℕ) (J : Finset ℕ) (hJ : ∀ j ∈ J, J0 ≤ j)
    (g : ℕ → ℝ) :
    (∑ j ∈ J, g (j - J0)) = ∑ m ∈ J.image (fun j => j - J0), g m := by
  have hinj : ∀ x ∈ J, ∀ y ∈ J, x - J0 = y - J0 → x = y := by
    intro x hx y hy h
    have hx1 : J0 ≤ x := hJ x hx
    have hy1 : J0 ≤ y := hJ y hy
    omega
  symm
  exact Finset.sum_image hinj

theorem sum_pow_halves_tail_le (J0 : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, J0 ≤ j) :
    (∑ j ∈ J, (1 / 2 : ℝ) ^ j) ≤ 2 * (1 / 2 : ℝ) ^ J0 := by
  have himg := sum_shift_eq J0 J hJ (fun m => (1 / 2 : ℝ) ^ (m + J0))
  have h1 : (∑ j ∈ J, (1 / 2 : ℝ) ^ j)
      = ∑ m ∈ J.image (fun j => j - J0), (1 / 2 : ℝ) ^ (m + J0) := by
    rw [← himg]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hle : J0 ≤ j := hJ j hj
    rw [Nat.sub_add_cancel hle]
  rw [h1]
  have h2 : (∑ m ∈ J.image (fun j => j - J0), (1 / 2 : ℝ) ^ (m + J0))
      = (1 / 2 : ℝ) ^ J0 * ∑ m ∈ J.image (fun j => j - J0), (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [pow_add]
    ring
  rw [h2]
  calc (1 / 2 : ℝ) ^ J0 * ∑ m ∈ J.image (fun j => j - J0), (1 / 2 : ℝ) ^ m
      ≤ (1 / 2 : ℝ) ^ J0 * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_pow_halves_le_two _)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J0)
    _ = 2 * (1 / 2 : ℝ) ^ J0 := by ring

theorem sum_succ_mul_pow_halves_tail_le (J0 : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, J0 ≤ j) :
    (∑ j ∈ J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j)
      ≤ 2 * ((J0 : ℝ) + 3) * (1 / 2 : ℝ) ^ J0 := by
  have himg := sum_shift_eq J0 J hJ
    (fun m => (((m + J0 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + J0))
  have h1 : (∑ j ∈ J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j)
      = ∑ m ∈ J.image (fun j => j - J0),
          (((m + J0 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + J0) := by
    rw [← himg]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hle : J0 ≤ j := hJ j hj
    rw [Nat.sub_add_cancel hle]
  rw [h1]
  set M : Finset ℕ := J.image (fun j => j - J0) with hMdef
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J0 := pow_nonneg (by norm_num) J0
  have hterm : ∀ m ∈ M,
      (((m + J0 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + J0)
        ≤ (((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0) * (1 / 2 : ℝ) ^ m
            + ((1 / 2 : ℝ) ^ J0) * ((m : ℝ) * (1 / 2 : ℝ) ^ m) := by
    intro m hm
    rw [pow_add]
    push_cast
    have hpowm : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith [hpow, hpowm, hm0]
  have hsum1 : (∑ m ∈ M, (((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0) * (1 / 2 : ℝ) ^ m)
      = ((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0 * ∑ m ∈ M, (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
  have hsum2 : (∑ m ∈ M, ((1 / 2 : ℝ) ^ J0) * ((m : ℝ) * (1 / 2 : ℝ) ^ m))
      = (1 / 2 : ℝ) ^ J0 * ∑ m ∈ M, (m : ℝ) * (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
  calc (∑ m ∈ M, (((m + J0 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + J0))
      ≤ ∑ m ∈ M, ((((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0) * (1 / 2 : ℝ) ^ m
            + ((1 / 2 : ℝ) ^ J0) * ((m : ℝ) * (1 / 2 : ℝ) ^ m)) :=
        Finset.sum_le_sum hterm
    _ = ((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0 * ∑ m ∈ M, (1 / 2 : ℝ) ^ m
          + (1 / 2 : ℝ) ^ J0 * ∑ m ∈ M, (m : ℝ) * (1 / 2 : ℝ) ^ m := by
        rw [Finset.sum_add_distrib, hsum1, hsum2]
    _ ≤ ((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0 * 2
          + (1 / 2 : ℝ) ^ J0 * 4 := by
        have h1 : (∑ m ∈ M, (1 / 2 : ℝ) ^ m) ≤ 2 := sum_pow_halves_le_two M
        have h2 : (∑ m ∈ M, (m : ℝ) * (1 / 2 : ℝ) ^ m) ≤ 4 :=
          sum_mul_pow_halves_le_four M
        have hc1 : (0 : ℝ) ≤ ((J0 : ℝ) + 1) * (1 / 2 : ℝ) ^ J0 := by positivity
        have hc2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J0 := hpow
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hc1)
          (mul_le_mul_of_nonneg_left h2 hc2)
    _ = 2 * ((J0 : ℝ) + 3) * (1 / 2 : ℝ) ^ J0 := by ring

end BandCollapse