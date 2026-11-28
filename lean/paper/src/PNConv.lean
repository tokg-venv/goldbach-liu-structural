import PNProd
import Mathlib

/-!
# Proposition 4.4: convergence of the Euler product P_N

`P_N(w)` is `prod over odd primes p not dividing N of (1 + p^(-w)/(p-2))`.
Since `|p^(-w)/(p-2)| <= p^(-Re w)` and `sum_n n^(-Re w)` converges for
`Re w > 1`, the terms are summable, and
`Summable.multipliable_one_add_of_summable` turns that into a convergent product. -/

open MeasureTheory

namespace BandCollapse

/-- **The terms of `P_N`'s Euler product are summable for `Re w > 1`.** -/
theorem summable_PNprod_term {N : ℕ} {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-w.re)) :=
    (Real.summable_nat_rpow).mpr (by linarith)
  refine Summable.of_norm_bounded
    (g := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} => (p : ℝ) ^ (-w.re))
    (hbase.subtype _) (fun p => ?_)
  have hp3 : (3:ℝ) ≤ (p : ℝ) := by
    have h2 := p.2.1.two_le
    have h3 := p.2.2.1
    exact_mod_cast (by omega : 3 ≤ (p : ℕ))
  have hpos : (0:ℝ) < (p : ℝ) := by linarith
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hnum : ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hden : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
    rw [hcast]
    have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < (p : ℝ) - 2)]
  rw [norm_div, hnum, hden, Real.rpow_neg hpos.le]
  have hle : (1:ℝ) ≤ (p : ℝ) - 2 := by linarith
  have hposw : (0:ℝ) < (p : ℝ) ^ w.re := Real.rpow_pos_of_pos hpos _
  rw [div_le_iff₀ (by linarith : (0:ℝ) < (p : ℝ) - 2)]
  have hinv : (0:ℝ) < ((p : ℝ) ^ w.re)⁻¹ := inv_pos.mpr hposw
  nlinarith [hinv, hle, hposw]



/-- **`P_N`'s Euler product converges for `Re w > 1`.** -/
theorem multipliable_PNprod {N : ℕ} {w : ℂ} (hw : 1 < w.re) :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) :=
  Complex.multipliable_one_add_of_summable (summable_PNprod_term hw)

end BandCollapse