import PNGram
import Mathlib

/-!
# Proposition 4.5: the P_N part of the holomorphy

`P_N` is a finite sum of products `g_chi(s) conj (g_chi(z))`, so it is
holomorphic in `s` wherever all the `g_chi` are.  Under `GRH(N)` the `g_chi`
are holomorphic on `Re s > 0`, since every odd character is nonprincipal; that
obligation is discharged by the `grh-lean` database rather than here.

Written as three composable steps: one summand, the summand with the odd
selector, then the sum. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **One summand of `P_N` is differentiable in the first variable.** -/
theorem differentiable_gchi_mul_conj {N : ℕ} [NeZero N]
    (z : ℂ) (χ : DirichletCharacter ℂ N)
    (h : Differentiable ℂ (gchi N χ)) :
    Differentiable ℂ (fun w => gchi N χ w * (starRingEnd ℂ) (gchi N χ z)) :=
  h.mul_const _

/-- **The summand of `P_N`, with its odd-character selector.** -/
theorem differentiable_PN_summand {N : ℕ} [NeZero N]
    (z : ℂ) (χ : DirichletCharacter ℂ N)
    (h : Differentiable ℂ (gchi N χ)) :
    Differentiable ℂ (fun w => (2 / (Nat.totient N : ℂ)) *
      (if χ.Odd then gchi N χ w * (starRingEnd ℂ) (gchi N χ z) else (0 : ℂ))) := by
  by_cases hodd : χ.Odd
  · simp only [hodd, ite_true]
    exact (differentiable_gchi_mul_conj z χ h).const_mul _
  · simp only [hodd, ite_false, mul_zero]
    exact differentiable_const (c := (0 : ℂ))

/-- **`P_N` is holomorphic in its first variable** where the `g_chi` are. -/
theorem PN_differentiable {N : ℕ} [NeZero N] (z : ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, Differentiable ℂ (gchi N χ)) :
    Differentiable ℂ (fun w => PN N w z) := by
  have hfun : (fun w => PN N w z)
      = ∑ χ : DirichletCharacter ℂ N,
          fun w => (2 / (Nat.totient N : ℂ)) *
            (if χ.Odd then gchi N χ w * (starRingEnd ℂ) (gchi N χ z)
             else (0 : ℂ)) := by
    funext w
    rw [PN_def', Finset.mul_sum]
    simp only [Finset.sum_apply]
  rw [hfun]
  exact Differentiable.sum (𝕜 := ℂ) (fun χ _ =>
    differentiable_PN_summand z χ (h χ))

end BandCollapse