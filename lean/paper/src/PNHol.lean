import PNGram
import Mathlib

/-!
# Proposition 4.5: one summand of P_N is holomorphic

`P_N` is a finite sum of products `g_chi(s) conj (g_chi(z))`, so if each
`g_chi` is holomorphic then each summand is holomorphic in `s`.  This is the
smallest composable step towards the `P_N` part of Proposition 4.5.

Under `GRH(N)` the `g_chi` are holomorphic on `Re s > 0` (every odd character
is nonprincipal); that obligation is discharged by the `grh-lean` database
rather than here. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **One summand of `P_N` is differentiable in the first variable.** -/
theorem differentiable_gchi_mul_conj {N : ℕ} [NeZero N]
    (z : ℂ) (χ : DirichletCharacter ℂ N)
    (h : Differentiable ℂ (gchi N χ)) :
    Differentiable ℂ (fun w => gchi N χ w * (starRingEnd ℂ) (gchi N χ z)) :=
  h.mul_const _

end BandCollapse