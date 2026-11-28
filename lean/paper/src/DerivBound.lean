import HalfPlane
import Mathlib

/-!
# The norm of the termwise derivative of a Dirichlet series

On `Re y > 1 + 2 eps`, the termwise derivative `a n (n^(-y) log n (-1))` is
bounded by `C log n n^(-(1+eps))`, summable by `LogBound`.

The half-plane has to be `1 + 2 eps` and not `1 + eps`: the coefficient growth
`|a n| <= C n^eps` eats one `eps` of the decay, so `Re y > 1 + eps` would only
give `log n n^(-1)`, which diverges.  With `Re y > 1 + 2 eps` the exponent is
`eps - Re y < -(1 + eps)` and the series converges. -/

open MeasureTheory

namespace BandCollapse

/-- **The bound on the termwise derivative.** -/
theorem norm_deriv_dirichlet_le {a : ℕ → ℂ} {C eps : ℝ} (hC : 0 ≤ C)
    (heps : 0 < eps) (h0 : a 0 = 0)
    (h : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ eps)
    {y : ℂ} (hy : 1 + 2 * eps < y.re) (n : ℕ) :
    ‖a n * ((n : ℂ) ^ ((-1 : ℂ) * y) * Complex.log (n : ℂ) * (-1))‖
      ≤ C * (Real.log n * (n : ℝ) ^ (-(1 + eps))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [h0, Real.log_zero]
  · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) :=
      (Complex.ofReal_log hpos.le).symm
    have hnorm_log : ‖Complex.log (n : ℂ)‖ = Real.log n := by
      rw [hlog, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hle)]
    have hpow : ‖(n : ℂ) ^ ((-1 : ℂ) * y)‖ = (n : ℝ) ^ (-y.re) := by
      have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp [Complex.mul_re]
    have hneg : ‖(-1 : ℂ)‖ = 1 := by simp
    rw [norm_mul, norm_mul, norm_mul, hpow, hnorm_log, hneg, mul_one]
    have hdecay : (n : ℝ) ^ (-y.re) ≤ (n : ℝ) ^ (-(1 + 2 * eps)) := by
      refine Real.rpow_le_rpow_of_exponent_le hle ?_
      linarith
    have hlogpos : (0:ℝ) ≤ Real.log n := Real.log_nonneg hle
    calc ‖a n‖ * ((n : ℝ) ^ (-y.re) * Real.log n)
        ≤ (C * (n : ℝ) ^ eps) * ((n : ℝ) ^ (-(1 + 2 * eps)) * Real.log n) :=
          mul_le_mul (h n) (mul_le_mul_of_nonneg_right hdecay hlogpos)
            (by positivity) (by positivity)
      _ = C * (Real.log n * (n : ℝ) ^ (-(1 + eps))) := by
          have hkey : (n : ℝ) ^ eps * (n : ℝ) ^ (-(1 + 2 * eps)) = (n : ℝ) ^ (-(1 + eps)) := by
            rw [← Real.rpow_add hpos]
            ring_nf
          calc C * (n : ℝ) ^ eps * ((n : ℝ) ^ (-(1 + 2 * eps)) * Real.log n)
              = C * Real.log n * ((n : ℝ) ^ eps * (n : ℝ) ^ (-(1 + 2 * eps))) := by ring
            _ = C * Real.log n * (n : ℝ) ^ (-(1 + eps)) := by rw [hkey]
            _ = C * (Real.log n * (n : ℝ) ^ (-(1 + eps))) := by ring

end BandCollapse