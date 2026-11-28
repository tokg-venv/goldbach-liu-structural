import Mathlib

/-!
# The statement layer for the matrix-element identity

Theorem 6.1 of the note says that the bilinear form `T_N v_g v_f` equals an
explicit finite sum of products `Lambda(m) Lambda(m + l N)` minus a model
term.  This file defines that arithmetic side so the identity can be stated
as an equation instead of prose.

`Lambda` is Mathlib's `ArithmeticFunction.vonMangoldt`.  The model term
`sum_k S(kN) J(k)` is not defined here: the singular series `S(kN)` is an
Euler product over the primes dividing `kN`, and `J` is the beta-type
kernel of the paper.  Defining them faithfully is part of the analytic
layer, which is not attempted here.
-/

namespace BandCollapse

open ArithmeticFunction

/-- The arithmetic side of the general matrix-element identity: the `+`-class
and `-`-class sums over the primes, truncated at the ranges `Lp` and `Lm`
that Theorem 6.1 gives. -/
noncomputable def lambdaSum (N M Lp Lm : ℕ) (f g : ℝ → ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
      (vonMangoldt m : ℝ) * f ((m : ℝ) / N) *
        ((∑ j ∈ Finset.Icc 1 Lp,
            (vonMangoldt (m + j * N) : ℝ) * g (((m + j * N : ℕ) : ℝ) / N))
          - (∑ j ∈ Finset.Icc 1 Lm,
            (vonMangoldt (j * N - m) : ℝ) * g (((j * N - m : ℕ) : ℝ) / N)))

/-- The diagonal contribution, which is what survives under the band-limit
condition of Theorem 3.1. -/
noncomputable def diagonalSum (N : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (N - 1),
    (vonMangoldt n : ℝ) ^ 2 / (n : ℝ) * h n

/-- The plus-class sum is empty when the truncation is `0`. -/
lemma lambdaSum_zero_plus (N M Lm : ℕ) (f g : ℝ → ℝ) :
    lambdaSum N M 0 Lm f g
      = (1 / (N : ℝ)) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
          (vonMangoldt m : ℝ) * f ((m : ℝ) / N) *
            (-(∑ j ∈ Finset.Icc 1 Lm,
              (vonMangoldt (j * N - m) : ℝ) * g (((j * N - m : ℕ) : ℝ) / N))) := by
  unfold lambdaSum
  simp

end BandCollapse
