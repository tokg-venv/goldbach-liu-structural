import PNHol
import PNSymm
import Mathlib

/-!
# Proposition 3.2/4.5: P_N is antiholomorphic in its second variable

The paper is explicit: the kernel `P_N(s, z-bar)` 'is holomorphic in the first
variable and antiholomorphic in the second'.  Concretely, `P_N(s,.)` carries a
conjugation, and what is holomorphic is its conjugate.

The proof is one line from the Hermitian symmetry: `conj (P_N(s,z)) = P_N(z,s)`
by `PN_conj_symm`, and `P_N(.,s)` is holomorphic by `PN_differentiable`. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **The conjugate of `P_N(s,.)` is holomorphic**, i.e. `P_N(s,.)` is
antiholomorphic. -/
theorem PN_conj_differentiable {N : ℕ} [NeZero N] (s : ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, Differentiable ℂ (gchi N χ)) :
    Differentiable ℂ (fun z => (starRingEnd ℂ) (PN N s z)) := by
  have hfun : (fun z => (starRingEnd ℂ) (PN N s z)) = fun z => PN N z s := by
    funext z
    rw [PN_conj_symm]
    simp
  rw [hfun]
  exact PN_differentiable s h

end BandCollapse