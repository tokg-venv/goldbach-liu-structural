import LogBound
import Operator
import Mathlib

/-!
# Polynomial growth of the von Mangoldt square

`Lambda(n)^2` is `O(n^eps)` for every `eps > 0`: `Lambda(n) <= log n` and
`log n <= (2/eps) n^(eps/2)` give `Lambda(n)^2 <= (4/eps^2) n^eps`.  This is the
growth hypothesis of the Dirichlet-series differentiability for `D_N`. -/

open MeasureTheory ArithmeticFunction

namespace BandCollapse

/-- **`Lambda(n)^2 = O(n^eps)`.** -/
theorem norm_vonMangoldt_sq_le {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    ‖(vonMangoldt n : ℂ) ^ 2‖ ≤ (4 / eps ^ 2) * (n : ℝ) ^ eps := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Real.zero_rpow (ne_of_gt heps)]
  · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnonneg : (0:ℝ) ≤ (vonMangoldt n : ℝ) := vonMangoldt_nonneg
    have hLe : ((vonMangoldt n : ℝ)) ≤ (2 / eps) * (n : ℝ) ^ (eps / 2) := by
      have hlog := log_le_mul_rpow heps n
      exact vonMangoldt_le_log.trans hlog
    have hsq : ((vonMangoldt n : ℝ)) ^ 2 ≤ ((2 / eps) * (n : ℝ) ^ (eps / 2)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hLe 2
    have hnorm : ‖(vonMangoldt n : ℂ) ^ 2‖ = ((vonMangoldt n : ℝ)) ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    rw [hnorm]
    refine hsq.trans_eq ?_
    rw [mul_pow, show ((n : ℝ) ^ (eps / 2)) ^ 2 = (n : ℝ) ^ eps by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; ring_nf]
    ring

end BandCollapse