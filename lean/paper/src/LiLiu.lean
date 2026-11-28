import Mathlib

/-!
# The statement layer for Li--Liu

Li and Liu's conditional proof rests on the generalized Riemann hypothesis
for the Dirichlet `L`-functions of conductor dividing `N`.  That hypothesis
can be written down in Lean today, because Mathlib has `DirichletCharacter`
and its `LFunction`.  This file fixes the statement so that later theorems
can be stated against it.

The remaining nine analytic inputs of Li--Liu (their Propositions 4.5, 5.3,
7.4, Lemmas 3.4, ...) concern objects -- the residual operator `T_N` on a
Hardy space of a vertical strip, its reproducing kernel, and the contour
integrals defining `E_N` -- that Mathlib does not yet have.  They are *not*
stated here: writing them against undefined objects would give an empty
interface, and an empty interface proves nothing.  See `../README.md`.
-/

namespace BandCollapse

/-- **GRH(N)**: every zero in the critical strip of every Dirichlet
`L`-function of conductor dividing `N` has real part `1/2`.  This is the
hypothesis `GRH(N)` of Li--Liu, in Mathlib's terms. -/
def GRHMod (N : ℕ) [NeZero N] : Prop :=
  ∀ (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- The half-plane form of the same hypothesis: for a character modulo `N`,
`L(s, chi)` does not vanish to the right of the critical line. -/
def GRHHalfPlane (N : ℕ) [NeZero N] : Prop :=
  ∀ (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- A Dirichlet character takes the value `1` or `-1` at `-1`; the two cases
are the even and the odd characters. -/
lemma apply_neg_one_eq_one_or_neg_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : (χ (-1)) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq]
    simp
  exact sq_eq_one_iff.mp hsq

/-- The parity dichotomy of Li--Liu: every character is even or odd. -/
lemma even_or_odd_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.Odd ∨ ¬ χ.Odd := by
  rcases apply_neg_one_eq_one_or_neg_one χ with h | h
  · right
    intro hodd
    rw [DirichletCharacter.Odd] at hodd
    rw [h] at hodd
    norm_num at hodd
  · left
    rw [DirichletCharacter.Odd]
    exact h

end BandCollapse
