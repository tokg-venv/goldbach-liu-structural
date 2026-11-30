import ENHol
import KN212
import Mathlib

/-!
# Proposition 4.5 in concrete form

`ENHol.EN_differentiableAt` assembles `E_N = P_N - D_N - K_N` from the holomorphy of
its three parts, taking the `K_N` part as a hypothesis.  Substituting the concrete
`KN212` gives an unconditional statement about the object `E_N` built from formula
(2.12).

The hypotheses are what they are: `hP` is holomorphy of the `g_chi`, which `GRH(N)`
supplies, and the strip conditions are the paper's.  (Until 2026-11-30 the statement also
asked for `Re (s + z) > 1`, "where the Euler product lives"; it lives on `Re (s + z) > 0`.) -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **`E_N` with `K_N` from (2.12) is holomorphic in the first variable.** -/
theorem EN_differentiableAt_KN212 {N : ℕ} [NeZero N] (S : ℂ) {s z : ℂ}
    (hP : ∀ χ : DirichletCharacter ℂ N, Differentiable ℂ (gchi N χ))
    (hs1 : 0 < s.re) (hs2 : s.re < 3 / 2) (hz1 : 0 < z.re) (hz2 : z.re < 3 / 2) :
    DifferentiableAt ℂ (fun w : ℂ => EN N (fun a b => KN212 N S a b) w z) s := by
  refine EN_differentiable_fst (PN_differentiable z hP).differentiableAt ?_ ?_
  · have hre : 0 < (s + z).re := by
      rw [Complex.add_re]
      linarith
    have hD := DN_differentiableAt (N := N) (eps := (s + z).re / 4) (by linarith)
      (w := s + z) (by
        have hre' : (1 + (s + z)).re = 1 + (s + z).re := by simp [Complex.add_re]
        rw [hre']
        linarith)
    exact hD.comp s (differentiableAt_id.add (differentiableAt_const (c := z)))
  · exact KN212_differentiableAt (N := N) (Nat.pos_of_ne_zero (NeZero.ne N)) S
      hs1 hs2 hz1 hz2

end BandCollapse
