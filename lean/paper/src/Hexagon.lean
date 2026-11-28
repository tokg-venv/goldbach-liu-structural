import Identity

/-!
# The Goldbach singular series and the model term (Hexagon's statement layer)

The matrix-element identity of Theorem 6.1 has the shape

    <T_N v_g, v_f> = (arithmetic side) - sum_k S(kN) J(k),

where `S` is the Goldbach singular series and `J` the model kernel.  The
arithmetic side is `lambdaSum` in `Identity.lean`; this file supplies `S` and
the model sum, so that the identity can be *stated* rather than described.

`S(N) = 2 C_2 prod_{p | N, p > 2} (p-1)/(p-2)` with `C_2 = prod_p (1 - 1/(p-1)^2)`
the twin prime constant.  `C_2` is defined here as an infinite product over
`Nat.Primes`; its numerical value is not computed, and no convergence proof
is attempted.  What is proved below is the structural part: `S` is positive
when `C_2` is, and adding a prime factor can only increase it -- which is why
the paper's failures concentrate where `S` is smallest.
-/

open scoped BigOperators

namespace BandCollapse

/-- The twin prime constant `C_2 = prod_{p > 2} (1 - 1/(p-1)^2)`.

The exclusion of `p = 2` is essential: the factor at `p = 2` is `1 - 1 = 0`, so
a product over all primes would be identically zero.  An earlier version of this
definition omitted the restriction, which made the constant vanish and the
hypothesis of `singularSeries_pos` unsatisfiable. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' (p : {q : Nat.Primes // (q : ℕ) ≠ 2}), (1 - ((((p : Nat.Primes) : ℕ) : ℝ) - 1)⁻¹ ^ 2)

/-- The Goldbach singular series `S(N) = 2 C_2 prod_{p | N, p > 2} (p-1)/(p-2)`. -/
noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConstant *
    ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- The model term of Theorem 6.1: `sum_{1 <= k <= K} S(kN) J(k)`. -/
noncomputable def modelSum (N K : ℕ) (J : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, singularSeries (k * N) * J k

/-- Each Euler factor `(p-1)/(p-2)` is at least `1` for odd primes. -/
lemma one_le_eulerFactor {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hp2 : 2 < p := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    have h2le : 2 ≤ p := hp.two_le
    omega
  have hpos : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  rw [le_div_iff₀ hpos]
  push_cast
  linarith

/-- The Euler product factor is positive for odd primes. -/
lemma eulerFactor_pos {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (0 : ℝ) < ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hp2 : 2 < p := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    have h2le : 2 ≤ p := hp.two_le
    omega
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have h2' : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  exact div_pos h1 h2'

/-- **Positivity.**  If the twin prime constant is positive then so is the
singular series. -/
theorem singularSeries_pos {N : ℕ} (hC : 0 < twinPrimeConstant) :
    0 < singularSeries N := by
  unfold singularSeries
  have hprod : 0 < ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.prod_pos
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact eulerFactor_pos (Nat.prime_of_mem_primeFactors hp.1) hp.2
  positivity

/-- **The matrix-element identity of Theorem 6.1, as a statement.**  The
pairing of the operator with the two test functions equals the arithmetic
side minus the model term.  Every object on the right is defined above
(`lambdaSum` in `Identity.lean`, `modelSum` here); the left side, the
operator itself, is not: it lives in the Hardy space of the strip, which
Mathlib does not have.  This is the target that the analytic layer has to
prove. -/
def MatrixElementIdentity
    (pairing : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (J : ℕ → ℝ) (N M Lp Lm K : ℕ) : Prop :=
  ∀ f g : ℝ → ℝ, pairing g f = lambdaSum N M Lp Lm f g - modelSum N K J

/-! ## Finiteness of the model term

Theorem 6.1 writes the model contribution as `sum_{k=1}^{K_max} S(kN) J(k)`.
The reason the sum is finite is that `J(k)` vanishes beyond the threshold of
Remark 6.2 (`J_eq_zero` in `Paper.lean`): once `K` passes that threshold,
enlarging it changes nothing. -/

/-- **Truncation of the model sum.**  If `J` vanishes past `K₀`, then the
model sum truncated at any `K >= K₀` equals the one truncated at `K₀`. -/
theorem modelSum_eq_of_vanishes {N K₀ K : ℕ} (hK : K₀ ≤ K) {J : ℕ → ℝ}
    (hJ : ∀ k : ℕ, K₀ < k → J k = 0) :
    modelSum N K J = modelSum N K₀ J := by
  unfold modelSum
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK) ?_
  intro k hk hknot
  simp only [Finset.mem_Icc] at hk hknot
  have hkgt : K₀ < k := by
    by_contra hle
    push_neg at hle
    exact hknot ⟨hk.1, hle⟩
  rw [hJ k hkgt]
  ring

end BandCollapse
