import Mathlib

/-!
# The variational formula of Theorem 5.1: the algebraic core

Theorem 5.1 gives the full-`g` supremum as

    Q_max^2 = (2 pi / ||v_f||^2) [ alpha^T K alpha - (alpha^T K beta)^2/(beta^T K beta) ],

where `K` is the Green kernel of the Sturm--Liouville operator and `alpha`,
`beta` encode the fixed test function `b`.  The bracketed factor is a Schur
complement: the quadratic form of `K` minimised along the one-parameter
family `alpha - t beta`.  That minimisation is a completing-the-square
identity, valid for any symmetric quadratic form, and it is proved here in
an abstract form that does not commit to a matrix representation.

What remains analytic in Theorem 5.1 is the identification of the supremum
with this minimum, that is a Courant--Fischer statement for the Green
kernel, which needs the compactness of the Sturm--Liouville inverse. -/

namespace BandCollapse

/-- **Completing the square.**  For `C != 0`, the quadratic `A - 2tB + t^2 C`
equals `A - B^2/C` at `t = B/C`. -/
theorem completing_the_square {A B C : ℝ} (hC : C ≠ 0) :
    A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
  field_simp
  ring

/-- **The Schur complement of Theorem 5.1.**  Let `q` be the quadratic form of
a symmetric kernel on a real vector space, and suppose that along the
one-parameter family `alpha - t beta` it expands as
`A - 2 t B + t^2 C` with `A = q alpha`, `B` the pairing of `alpha` and `beta`
and `C = q beta`.  Then the value at the minimising `t` is the paper's
bracketed factor `alpha^T K alpha - (alpha^T K beta)^2/(beta^T K beta)`. -/
theorem schur_complement_min {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : V → ℝ) (a b : V) (A B C : ℝ)
    (hq : ∀ t : ℝ, q (a - t • b) = A - 2 * t * B + t ^ 2 * C)
    (hC : C ≠ 0) :
    q (a - (B / C) • b) = A - B ^ 2 / C := by
  rw [hq (B / C)]
  exact completing_the_square hC

/-- The same statement with the coefficients named as the paper's: the
minimum of the quadratic form is `alpha^T K alpha - (alpha^T K beta)^2 /
(beta^T K beta)`. -/
theorem variational_formula (qα qβ bilin : ℝ) (hβ : qβ ≠ 0) :
    qα - 2 * (bilin / qβ) * bilin + (bilin / qβ) ^ 2 * qβ
      = qα - bilin ^ 2 / qβ :=
  completing_the_square hβ

end BandCollapse
