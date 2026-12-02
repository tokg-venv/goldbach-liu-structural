import Mathlib

/-!
# Finite strip sums for the zero-series estimate (Lemma 3.4, (3.9))

The near-region estimate in the proof of (3.9) needs the partial-fraction identity

  Σ_{j=0}^{n} 1/((1+j)(1+n-j)) = 2 H_{n+1}/(n+2),

and the harmonic bound `H_m ≤ 1 + log m`.  Both are recorded here.
-/

namespace BandCollapse

open scoped BigOperators

/-- Partial fractions for the unit strips: `1/((1+j)(1+n-j))`. -/
theorem sum_range_inv_mul (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((1 + (j : ℝ)) * (1 + (n : ℝ) - (j : ℝ))))
      = 2 * (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 + (j : ℝ))) / ((n : ℝ) + 2) := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpt : ∀ j ∈ Finset.range (n + 1),
      (1 : ℝ) / ((1 + (j : ℝ)) * (1 + (n : ℝ) - (j : ℝ)))
        = ((1 : ℝ) / (1 + (j : ℝ)) + (1 : ℝ) / (1 + (n : ℝ) - (j : ℝ)))
            / ((n : ℝ) + 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hj
    have h1 : (1 : ℝ) + (j : ℝ) ≠ 0 := by positivity
    have h2 : (1 : ℝ) + (n : ℝ) - (j : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
  have hrefl : (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 + (n : ℝ) - (j : ℝ)))
      = ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 + (j : ℝ)) := by
    have hpt2 : ∀ j ∈ Finset.range (n + 1),
        (1 : ℝ) / (1 + (n : ℝ) - (j : ℝ)) = (1 : ℝ) / (1 + ((n - j : ℕ) : ℝ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjle : j ≤ n := Nat.le_of_lt_succ hj
      have hcast : (1 : ℝ) + (n : ℝ) - (j : ℝ) = 1 + ((n - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjle]
        ring
      rw [hcast]
    rw [Finset.sum_congr rfl hpt2]
    have h := Finset.sum_range_reflect (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ))) (n + 1)
    simpa [Nat.succ_sub_one] using h
  rw [Finset.sum_add_distrib, hrefl]
  ring

/-- The harmonic sum is at most `1 + log(n+1)` (proved by induction). -/
theorem sum_range_inv_succ_le (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (1 + (j : ℝ)))
      ≤ 1 + Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hterm : (1 : ℝ) / (1 + ((m + 1 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 2) := by
      push_cast
      ring_nf
    have hstep : (1 : ℝ) / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) := by
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlog : Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ -(1 / ((m : ℝ) + 2)) := by
        have h := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < ((m : ℝ) + 1) / ((m : ℝ) + 2) by positivity)
        rw [show ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -(1 / ((m : ℝ) + 2)) by
          field_simp
          ring] at h
        exact h
      have hsplit : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)
          = -Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
        have hdiv := Real.log_div h2.ne' h1.ne'
        have hinv : Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))
            = -Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
          rw [show ((m : ℝ) + 2) / ((m : ℝ) + 1)
              = (((m : ℝ) + 1) / ((m : ℝ) + 2))⁻¹ by
            field_simp, Real.log_inv]
        linarith
      rw [hsplit]
      linarith
    calc (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (1 + (j : ℝ)))
          + (1 : ℝ) / (1 + ((m + 1 : ℕ) : ℝ))
        = (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (1 + (j : ℝ))) + 1 / ((m : ℝ) + 2) := by
          rw [hterm]
      _ ≤ (1 + Real.log ((m : ℝ) + 1)) + (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) :=
          add_le_add ih hstep
      _ = 1 + Real.log (((m + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          ring

end BandCollapse