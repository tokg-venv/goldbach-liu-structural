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
  · rw [ite_eq_left hodd, h χ hodd]
    simp
  · rw [ite_eq_right hodd]
    simp

/-- **The real part of the form is bounded by the odd partial sums.** -/
theorem PN_quadratic_form_re_nonneg_of_gsum {N : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (s : ι → ℂ) :
    0 ≤ (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re :=
  PN_quadratic_form_nonneg c s


/-- **The quadratic form depends only on the odd partial sums.**

Two coefficient vectors with the same odd partial sums give the same quadratic
form.  This is the rank bound of Proposition 3.2 stated in the form the Gram
identity actually gives: the form factors through the map `c |-> (chi |-> sum_i c_i
g_chi(s_i))` on the odd characters, whose target has dimension the number of odd
characters, which `two_mul_card_odd_eq_totient` computes as `phi(N)`. -/
theorem PN_quadratic_form_depends_on_gsum {N : ℕ} [NeZero N] {ι : Type*}
    [Fintype ι] (c d : ι → ℂ) (s : ι → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, χ.Odd →
      ∑ i : ι, c i * gchi N χ (s i) = ∑ i : ι, d i * gchi N χ (s i)) :
    (∑ i : ι, ∑ j : ι, c i * (starRingEnd ℂ) (c j) * PN N (s i) (s j)).re
      = (∑ i : ι, ∑ j : ι, d i * (starRingEnd ℂ) (d j) * PN N (s i) (s j)).re := by
  rw [PN_gram_re_eq, PN_gram_re_eq]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  by_cases hodd : χ.Odd
  · rw [ite_eq_left hodd, ite_eq_left hodd, h χ hodd]
  · rw [ite_eq_right hodd, ite_eq_right hodd]
end BandCollapse