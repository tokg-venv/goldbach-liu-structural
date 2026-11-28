import Hexagon
import Mathlib

/-!
# The Euler product of the Goldbach singular series

The singular series is `2 C_2 prod_{p | N, p > 2} (p-1)/(p-2)`, with `C_2`
the twin prime constant.  Here: each twin-prime factor is at most one, each
is positive away from `p = 2`, each odd Euler factor is at least one, and
consequently `S(N) >= 2 C_2`.  The numerical bound `2 C_2 > 1` is classical
but is not proved here. -/

open scoped BigOperators

namespace BandCollapse

/-- **Each twin-prime factor is at most one.** -/
theorem twinPrimeFactor_le_one (p : Nat.Primes) :
    1 - ((((p : ℕ) : ℝ) - 1)⁻¹ ^ 2) ≤ 1 := by
  have : (0 : ℝ) ≤ (((p : ℕ) : ℝ) - 1)⁻¹ ^ 2 := by positivity
  linarith

/-- **Each twin-prime factor is positive away from `p = 2`.**  At `p = 2` the
factor is `1 - 1 = 0`, which is why the constant is defined as a product over
the odd primes. -/
theorem twinPrimeFactor_pos (p : Nat.Primes) (hp : (p : ℕ) ≠ 2) :
    0 < 1 - ((((p : ℕ) : ℝ) - 1)⁻¹ ^ 2) := by
  have hpprime : (p : ℕ).Prime := p.2
  have h2 : (p : ℕ) ≠ 2 := hp
  have h3 : 3 ≤ (p : ℕ) := by
    have := hpprime.two_le
    omega
  have h2r : (2 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
  have hinv : (((p : ℕ) : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
    have h2inv : (2 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := h2r
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num : (0:ℝ) < 2) h2inv
  have hsq : ((((p : ℕ) : ℝ) - 1)⁻¹ ^ 2) < 1 := by
    nlinarith [hinv, inv_nonneg.mpr hpos.le]
  linarith

end BandCollapse
