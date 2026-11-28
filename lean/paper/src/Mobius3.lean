import Mobius2
import Mathlib

/-!
# The pointwise algebra of the Moebius substitution

For `0 < t < 1` and `h > 0`, the substitution `x = ht/(1-t)` turns the
integrand of the first Beta identity of (4.2) into a multiple of the Beta
integrand:

  (h/(1-t)^2) * (ht/(1-t))^(-1/2-s) * (h/(1-t))^(-1/2-z)
    = h^(-(s+z)) * t^(-1/2-s) * (1-t)^(s+z-1).

All bases are positive reals, so every complex power is `exp (log base * w)`
and the identity becomes exponent arithmetic. -/

open MeasureTheory

namespace BandCollapse

/-- A complex power of a positive real is an exponential. -/
theorem ofReal_cpow_eq_exp {q : ℝ} (hq : 0 < q) (w : ℂ) :
    ((q : ℂ) ^ w) = Complex.exp (((Real.log q : ℝ) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')]
  congr 1
  rw [← Complex.ofReal_log hq.le]

/-- **The transformed integrand of (4.2) identity 1.** -/
theorem mobius_integrand_eq {s z : ℂ} {h t : ℝ} (hh : 0 < h)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ((h / (1 - t) ^ 2 : ℝ) : ℂ) *
      (((h * t / (1 - t) : ℝ) : ℂ) ^ (-(1 / 2) - s) *
        (((h * t / (1 - t) : ℝ) : ℂ) + (h : ℂ)) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) *
        (((t : ℝ) : ℂ) ^ (-(1 / 2) - s) * (((1 - t : ℝ)) : ℂ) ^ (s + z - 1)) := by
  obtain ⟨ht0, ht1⟩ := ht
  have h1 : (0:ℝ) < 1 - t := by linarith
  have hx : (0:ℝ) < h * t / (1 - t) := by positivity
  have hq : (0:ℝ) < h / (1 - t) := by positivity
  have hJpos : (0:ℝ) < h / (1 - t) ^ 2 := by positivity
  have hxhr : h * t / (1 - t) + h = h / (1 - t) := by
    field_simp
    ring
  have hxh : ((h * t / (1 - t) : ℝ) : ℂ) + (h : ℂ) = ((h / (1 - t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, hxhr]
  rw [hxh]
  have hJreal : h / (1 - t) ^ 2 = Real.exp (Real.log h - 2 * Real.log (1 - t)) := by
    rw [Real.exp_sub, Real.exp_log hh]
    have hsq : Real.exp (2 * Real.log (1 - t)) = (1 - t) ^ 2 := by
      rw [show (2:ℝ) * Real.log (1 - t) = Real.log ((1 - t) ^ 2) from by
        rw [Real.log_pow]
        push_cast
        ring]
      rw [Real.exp_log (by positivity : (0:ℝ) < (1 - t) ^ 2)]
    rw [hsq]
  have hJ : ((h / (1 - t) ^ 2 : ℝ) : ℂ)
      = Complex.exp (((Real.log h - 2 * Real.log (1 - t) : ℝ)) : ℂ) := by
    rw [hJreal]
    exact Complex.ofReal_exp _
  rw [hJ]
  rw [ofReal_cpow_eq_exp hx, ofReal_cpow_eq_exp hq,
    ofReal_cpow_eq_exp hh, ofReal_cpow_eq_exp ht0,
    ofReal_cpow_eq_exp h1]
  have lx : ((Real.log (h * t / (1 - t)) : ℝ) : ℂ)
      = ((Real.log h + Real.log t - Real.log (1 - t) : ℝ) : ℂ) := by
    rw [Real.log_div (by positivity) (ne_of_gt h1),
      Real.log_mul (ne_of_gt hh) (ne_of_gt ht0)]
  have lq : ((Real.log (h / (1 - t)) : ℝ) : ℂ)
      = ((Real.log h - Real.log (1 - t) : ℝ) : ℂ) := by
    rw [Real.log_div (ne_of_gt hh) (ne_of_gt h1)]
  rw [lx, lq]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end BandCollapse