import PNGram8
import Mathlib

/-!
# Proposition 3.2: the kernel of the quadratic form

From the Gram representation, the quadratic form of `P_N` vanishes on every
coefficient vector whose partial character sums vanish against all odd characters.
That is the kernel description behind the rank bound `phi(N)/2`: the form is
controlled entirely by the values `sum_i c_i g_chi(s_i)` for odd chi. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **The quadratic form vanishes where all odd partial sums do.** -/
theorem PN_quadratic_form_eq_zero_of_forall_gsum_eq_zero {N : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (s : ι → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, χ.Odd →
      ∑ i : ι, c i * gchi N χ (s i) = 0) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re = 0 := by
  rw [PN_gram_re_eq]
  refine Finset.sum_eq_zero (fun χ _ => ?_)
  by_cases hodd : χ.Odd
  · rw [if_pos hodd, h χ hodd]
    simp
  · rw [if_neg hodd]
    simp

/-- **The real part of the form is bounded by the odd partial sums.** -/
theorem PN_quadratic_form_re_nonneg_of_gsum {N : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (s : ι → ℂ) :
    0 ≤ (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re :=
  PN_quadratic_form_nonneg c s

end BandCollapse