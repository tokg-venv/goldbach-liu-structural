import PNGram6
import Mathlib

/-!
# Proposition 3.2: the quadratic form of P_N is a sum of squared norms

Restating the Gram identity with `normSq`, so that the nonnegativity is
apparent:

  sum_{i,j} c_i conj(c_j) P_N(s_i,s_j)
    = sum_chi (2/phi(N)) (if chi.Odd then normSq (sum_i c_i g_chi(s_i)) else 0).

Each summand is a nonnegative real, so the whole form is real and nonnegative.
-/

open MeasureTheory
open Classical

namespace BandCollapse

/-- The product with the conjugate is the norm squared. -/
theorem mul_conj_eq_ofReal_normSq (z : ℂ) :
    z * (starRingEnd ℂ) z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.normSq_apply]
  push_cast
  apply Complex.ext <;> simp <;> ring

/-- **The Gram identity in squared-norm form.** -/
theorem PN_gram_normSq {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j))
      = ∑ χ : DirichletCharacter ℂ N, (2 / (Nat.totient N : ℂ)) *
          (if χ.Odd
           then ((Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) : ℝ) : ℂ)
           else (0 : ℂ)) := by
  rw [PN_gram]
  refine Finset.sum_congr rfl (fun (χ : DirichletCharacter ℂ N) _ => ?_)
  by_cases h : χ.Odd
  · simp only [h, if_true]
    congr 1
    rw [mul_conj_eq_ofReal_normSq]
  · simp only [h, if_false]


/-- **The real form of the Gram identity is nonnegative.** -/
theorem PN_gram_real_nonneg {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    0 ≤ ∑ χ : DirichletCharacter ℂ N, (2 / (Nat.totient N : ℝ)) *
          (if χ.Odd then Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) else 0) := by
  apply Finset.sum_nonneg
  intro χ _
  split_ifs with h
  · exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  · simp

/-- **The quadratic form is real and nonnegative.** -/
theorem PN_gram_re_eq {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re
      = ∑ χ : DirichletCharacter ℂ N, (2 / (Nat.totient N : ℝ)) *
          (if χ.Odd then Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) else 0) := by
  rw [PN_gram_normSq]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun (χ : DirichletCharacter ℂ N) _ => ?_)
  rw [Complex.mul_re]
  split_ifs with h
  · simp [Complex.ofReal_re, Complex.ofReal_im]
  · simp

end BandCollapse