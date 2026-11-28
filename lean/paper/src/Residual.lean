import PNHol
import Operator
import Mathlib

/-!
# Proposition 4.5: the residual kernel E_N

Li--Liu define the arithmetic residual

  E_N(s,z) = P_N(s,z) - D_N(s+z) - K_N(s,z),

and prove it holomorphic on `0 < Re s, Re z < 3/2` under `GRH(N)`.  This
file introduces `E_N` and proves the assembly: if each of the three parts is
holomorphic in the first variable, so is `E_N`.  The three holomorphy
obligations themselves are separate -- `P_N` is done in `PNHol`, `D_N` needs
L-series convergence and `K_N` is Proposition 4.4. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **The arithmetic residual kernel** of Proposition 4.5. -/
noncomputable def EN (N : ℕ) [NeZero N] (K : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ :=
  PN N s z - DN N (s + z) - K s z

/-- **`E_N` is holomorphic in the first variable** as soon as its three parts
are. -/
theorem EN_differentiable_fst {N : ℕ} [NeZero N] {K : ℂ → ℂ → ℂ} {s z : ℂ}
    (hP : DifferentiableAt ℂ (fun w => PN N w z) s)
    (hD : DifferentiableAt ℂ (fun w => DN N (w + z)) s)
    (hK : DifferentiableAt ℂ (fun w => K w z) s) :
    DifferentiableAt ℂ (fun w => EN N K w z) s := by
  unfold EN
  exact (hP.sub hD).sub hK

end BandCollapse