import Mathlib

/-!
# Theorem 5.1: the variational formula

Theorem 5.1 of the paper evaluates the supremum of the bilinear form over all
admissible `g` as

    Q_max^2 = (2 pi / ||v_f||^2) [ alpha^T K alpha - (alpha^T K beta)^2/(beta^T K beta) ],

where `K` is the Green kernel of the Sturm--Liouville operator.  Two
ingredients are needed: the variational characterisation of the operator norm
(the Courant--Fischer step), and the explicit value of the minimum along the
family `alpha - t beta` (a Schur complement).  Both are recorded here.

Mathlib supplies the Courant--Fischer step as
`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient` in
`Analysis/InnerProductSpace/Rayleigh.lean`; the Schur complement is a
completing-the-square identity and is proved from scratch.

The variational inequality `|<Tx,x>| <= ||T|| ||x||^2` proved here is the
one quoted as `Q <= ||T_N||` in the proof of Theorem 7.1. -/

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

/-- The same statement with the coefficients named as the paper's. -/
theorem variational_formula (qα qβ bilin : ℝ) (hβ : qβ ≠ 0) :
    qα - 2 * (bilin / qβ) * bilin + (bilin / qβ) ^ 2 * qβ
      = qα - bilin ^ 2 / qβ :=
  completing_the_square hβ

/-! ## The Courant--Fischer step -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **The operator norm is the supremum of the Rayleigh quotient**, for a
symmetric operator.  Mathlib's `norm_eq_iSup_rayleighQuotient`, recorded here
because it is the Courant--Fischer step of Theorem 5.1. -/
theorem norm_eq_iSup_rayleigh (T : E →L[ℝ] E) (hT : T.IsSymmetric) :
    ‖T‖ = ⨆ x : E, |T.rayleighQuotient x| :=
  T.norm_eq_iSup_rayleighQuotient hT

omit [CompleteSpace E] in
/-- **The variational inequality.**  Every vector gives a lower bound for the
operator norm: `|<Tx,x>| <= ||T|| ||x||^2`. -/
theorem abs_inner_apply_le (T : E →L[ℝ] E) (x : E) :
    |inner ℝ (T x) x| ≤ ‖T‖ * ‖x‖ ^ 2 := by
  have h1 : |inner ℝ (T x) x| ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm _ _
  have h2 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
  have hx : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  nlinarith [h1, h2, hx, norm_nonneg (T x)]

omit [CompleteSpace E] in
/-- **A unit vector gives a lower bound.**  Any normalised test vector
certifies `||T|| >= |<Tx,x>|`; this is the inequality used by the certified
violations of (R). -/
theorem le_norm_of_unit (T : E →L[ℝ] E) (x : E) (hx : ‖x‖ = 1) :
    |inner ℝ (T x) x| ≤ ‖T‖ := by
  have h := abs_inner_apply_le T x
  rw [hx] at h
  norm_num at h
  exact h

end BandCollapse
