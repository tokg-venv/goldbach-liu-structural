import Dirichlet
import Mathlib

/-!
# Convergence of Dirichlet series with polynomial growth

The version needed for `D_N`: if `|a n| <= C n^eps` with `eps > 0` then the
Dirichlet series converges for `Re s > 1 + eps`.  The coefficient at `n = 0` must
vanish (it does for the von Mangoldt function), which keeps the shift clean. -/

open MeasureTheory

namespace BandCollapse

/-- **Polynomial growth: convergence for `Re s > 1 + eps`.** -/
theorem summable_div_cpow_of_growth {a : ℕ → ℂ} {C eps : ℝ} (hC : 0 ≤ C)
    (_heps : 0 < eps) (h0 : a 0 = 0)
    (h : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ eps) {s : ℂ} (hs : 1 + eps < s.re) :
    Summable (fun n : ℕ => a n / (n : ℂ) ^ s) := by
  have hs' : 1 < (s - (eps : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hbdd : ∀ n : ℕ, ‖a n / (n : ℂ) ^ (eps : ℂ)‖ ≤ C := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [h0]
      exact hC
    · have hpos : (0:ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [norm_div, Complex.norm_cpow_real, Complex.norm_natCast]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos eps)]
      exact h n
  have hkey : Summable (fun n : ℕ =>
      (a n / (n : ℂ) ^ (eps : ℂ)) / (n : ℂ) ^ (s - (eps : ℂ))) :=
    summable_div_cpow_of_bounded hbdd hs'
  refine hkey.congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [h0]
  · have hx : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_div, ← Complex.cpow_add _ _ hx]
    congr 2
    ring

end BandCollapse