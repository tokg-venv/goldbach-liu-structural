import H0Seven12Arith
import Mathlib

/-!
# Lemma 4.3, the Euler-factor algebra behind (4.5)

The residue in (4.5) is `N/φ(N) = S(N) P_N(1)`.  The proof in Li--Liu is a
one-line Euler-product computation, and its entire algebraic content is the
identity

  `(1 - 1/(p-1)^2) * (1 + 1/(p(p-2))) = 1`   for every odd prime `p`,

equivalently `(p-1)/(p-2) = p/(p-1) * (1 + 1/(p(p-2)))`.

This module proves those two identities, and records them in the exact shape
in which the paper's computation uses them.  The remaining step of (4.5) --
assembling the infinite product `P_N(1)` with the product over the primes
dividing `N` and cancelling against `C_2` -- is a statement about splitting a
`tprod` over the odd primes into the divisors of `N` and their complement.
That assembly is not formalised here; see `docs/REMAINING.md`.

Nothing here depends on Lemma 3.4.
-/

namespace BandCollapse

/-- **The Euler-factor identity.**  For `p > 2`,
`(1 - (p-1)^{-2}) * (1 + 1/(p(p-2))) = 1`. -/
theorem eulerFactor_identity {p : ℝ} (hp : 2 < p) :
    (1 - (p - 1)⁻¹ ^ 2) * (1 + 1 / (p * (p - 2))) = 1 := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  field_simp
  ring

/-- **The ratio form used in (4.5).**  For `p > 2`,
`(p-1)/(p-2) = p/(p-1) * (1 + 1/(p(p-2)))`. -/
theorem eulerFactor_ratio {p : ℝ} (hp : 2 < p) :
    (p - 1) / (p - 2) = p / (p - 1) * (1 + 1 / (p * (p - 2))) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  field_simp
  ring

/-- **The same identity over a finite set of odd prime factors.**  This is the
form in which the computation of `S(N) P_N(1)` uses it: the product of the
`(1 - (p-1)^{-2})` over the prime divisors of `N` cancels the corresponding
factors of the Euler product. -/
theorem eulerFactor_prod_identity (s : Finset ℕ)
    (hodd : ∀ p ∈ s, (2 : ℝ) < (p : ℝ)) :
    (∏ p ∈ s, (1 - ((p : ℝ) - 1)⁻¹ ^ 2))
      * (∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun p hp => ?_)
  exact eulerFactor_identity (hodd p hp)

end BandCollapse
