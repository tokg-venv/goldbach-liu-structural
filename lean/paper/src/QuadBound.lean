import Mathlib

/-!
# The variational step behind the (R) certificates

`Certified.lean` turns two disjoint intervals into a refutation of (R); it needs a
*computable* `Q` with `Q ≤ ‖T_N‖`.  That is the variational bound: for an explicit test
vector `v` with `v ≠ 0`,

    Q  =  re ⟨v, T_N v⟩ / ‖v‖²   ≤  ‖T_N‖.

Formalised here in the generality needed (a continuous linear operator on a complex Hilbert
space).  This is the rigorous core of the certificate.  What is *not* formalised anywhere in
this repository is the numerical evaluation of that quotient and of `δ_N` -- `Certified.lean`
takes those two interval enclosures as hypotheses.
-/

namespace BandCollapse

/-- **Variational lower bound for the operator norm.**  The Rayleigh quotient of `T` at any
non-zero vector is at most `‖T‖`, so one explicit test vector gives a lower bound for the
norm -- which, against an upper bound for `δ_N`, refutes (R) at that `N`. -/
theorem variational_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (v : E) (hv : 0 < ‖v‖) :
    (inner (𝕜 := ℂ) v (T v)).re / ‖v‖ ^ 2 ≤ ‖T‖ := by
  have h1 : ‖inner (𝕜 := ℂ) v (T v)‖ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
  have h2 : ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  have h3 : ‖inner (𝕜 := ℂ) v (T v)‖ ≤ ‖T‖ * ‖v‖ ^ 2 := by
    calc ‖inner (𝕜 := ℂ) v (T v)‖ ≤ ‖v‖ * ‖T v‖ := h1
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
      _ = ‖T‖ * ‖v‖ ^ 2 := by ring
  have h4 : (inner (𝕜 := ℂ) v (T v)).re ≤ ‖inner (𝕜 := ℂ) v (T v)‖ := Complex.re_le_norm _
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ‖v‖ ^ 2)]
  exact le_trans h4 h3

end BandCollapse
