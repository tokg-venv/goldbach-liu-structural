import PNGram7
import Mathlib

/-!
# Proposition 3.2: the quadratic form is real and nonnegative

The real part of the quadratic form of `P_N` is the real expression proved
nonnegative in `PNGram7`.  The bridge is `map_sum` for `Complex.reCLM`; `.re`
itself is not a ring homomorphism, which is why the naive `map_sum` failed in
an earlier round. -/

open MeasureTheory
open Classical

namespace BandCollapse

theorem two_div_totient_eq {N : ℕ} :
    (2 / (Nat.totient N : ℂ)) = ((2 / (Nat.totient N : ℝ) : ℝ) : ℂ) := by
  push_cast
  ring

/-- **The quadratic form is real and equals the nonnegative expression.** -/
theorem PN_gram_re_eq {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re
      = ∑ χ : DirichletCharacter ℂ N, (2 / (Nat.totient N : ℝ)) *
          (if χ.Odd then Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) else 0) := by
  rw [PN_gram_normSq]
  change Complex.reCLM (∑ χ : DirichletCharacter ℂ N,
      (2 / (Nat.totient N : ℂ)) *
        (if χ.Odd then ((Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) : ℝ) : ℂ)
         else (0 : ℂ)))
    = ∑ χ : DirichletCharacter ℂ N, (2 / (Nat.totient N : ℝ)) *
        (if χ.Odd then Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) else 0)
  rw [map_sum Complex.reCLM]
  refine Finset.sum_congr rfl (fun (χ : DirichletCharacter ℂ N) _ => ?_)
  by_cases h : χ.Odd
  · simp only [h, ite_true]
    rw [show ((2 / (Nat.totient N : ℂ)) *
          ((Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) : ℝ) : ℂ))
        = ((2 / (Nat.totient N : ℝ) *
            Complex.normSq (∑ i : ι, c i * gchi N χ (s i)) : ℝ) : ℂ) from by
      rw [two_div_totient_eq]
      push_cast
      ring]
    exact Complex.ofReal_re _
  · simp only [h, ite_false]
    simp


/-- **Proposition 3.2: the quadratic form of `P_N` is nonnegative**, on the
Hermitian form.  This is the paper's 'the Hermitian kernel is positive
semidefinite'. -/
theorem PN_quadratic_form_nonneg {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → ℂ) :
    0 ≤ (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re := by
  rw [PN_gram_re_eq]
  exact PN_gram_real_nonneg c s

end BandCollapse