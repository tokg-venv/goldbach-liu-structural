import Residual
import DNHol
import PNHol
import Mathlib

/-!
# Proposition 4.5: holomorphy of the residual kernel E_N

`E_N = P_N - D_N - K_N`.  Two of the three parts are proved holomorphic in the
tree: `P_N` in `PNHol`, `D_N` in `DNHol`.  Here they are combined, with the
holomorphy of `K_N` taken as a hypothesis -- that is Proposition 4.4, which needs
the Gamma-factor cancellation of the zeta pole and is not formalized. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **`E_N` is holomorphic in the first variable**, given the `g_chi` and the
`K_N` part. -/
theorem EN_differentiableAt {N : ℕ} [NeZero N] {K : ℂ → ℂ → ℂ} {s z : ℂ}
    (hP : ∀ χ : DirichletCharacter ℂ N, Differentiable ℂ (gchi N χ))
    {eps : ℝ} (heps : 0 < eps) (hews : 1 + 2 * eps < (1 + (s + z)).re)
    (hK : DifferentiableAt ℂ (fun w => K w z) s) :
    DifferentiableAt ℂ (fun w => EN N K w z) s := by
  refine EN_differentiable_fst (PN_differentiable z hP).differentiableAt ?_ hK
  have hD := DN_differentiableAt (N := N) heps (w := s + z) hews
  exact hD.comp s (differentiableAt_id.add (differentiableAt_const (c := z)))

end BandCollapse