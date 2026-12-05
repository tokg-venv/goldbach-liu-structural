import ContourKernelBlocks
import H0Seven12Arith
import H0Seven12SN
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# A vacuity warning for the model term `K_N`

`KModel.KN` is defined from `H0Seven12SN.SN`, which is a `tsum` over `k` of
`singularSeries (k*N) * k^{-w}`.  That series is **not** summable when `Re w ≤ 1`:
`singularSeries` is bounded below by the positive constant `2 * twinPrimeConstant`, so the
terms do not decay fast enough.  Lean's `tsum` of a non-summable family is `0`, so on the
contour `Γ_N` (where `Re(s + conj z) = σ + τ ≤ 1/4`) the definition gives `KN = 0` and
`Kkernel = 0` *for the wrong reason*.

Consequences for the goal of proving Theorem 3.2:

* the K-block quadratic form `ContourKernelBlocks.KquadFormBlock` is identically zero
  *on the contour* under the current definition;
* therefore proving `KquadFormBlock = 0` from these definitions would be **vacuous** and
  would not formalize Li--Liu's Theorem 3.2;
* a faithful treatment needs the analytic continuation of `S_N` (e.g. the Euler product
  `S_N(w) = singularSeries N * ζ(w) * P_N(w)` on `Re w > 1`, continued to `Re w > 0`) and the
  continued `K_N` of (2.12); see `docs/LEMMA34-STATUS.md` §D.13/D.14 and the K-block report.

This file proves the vacuity facts (as evidence, not as a proof of Theorem 3.2).
-/

noncomputable section

open scoped BigOperators Topology

namespace BandCollapse

/-- The `k`-th term of `SN` has norm bounded below by `2 C₂ / k` on `Re w ≤ 1`. -/
theorem norm_SN_term_ge {N : ℕ} {w : ℂ} (hw : w.re ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (2 * twinPrimeConstant) * ((k : ℝ) ^ (-1 : ℝ))
      ≤ ‖(singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w))‖ := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hss : (2 * twinPrimeConstant : ℝ) ≤ singularSeries (k * N) :=
    singularSeries_ge'
  have hss0 : (0 : ℝ) ≤ singularSeries (k * N) := by
    have hc : (0 : ℝ) < 2 * twinPrimeConstant := by
      have := twinPrimeConstant_pos; linarith
    linarith
  have hnorm : ‖((k : ℂ) ^ (-w))‖ = (k : ℝ) ^ (-w.re) := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp]
    exact Complex.norm_cpow_eq_rpow_re_of_pos hk0 (-w)
  have hmono : (k : ℝ) ^ (-1 : ℝ) ≤ (k : ℝ) ^ (-w.re) := by
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    linarith
  rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hss0]
  have h1 : (2 * twinPrimeConstant) * ((k : ℝ) ^ (-1 : ℝ))
      ≤ singularSeries (k * N) * ((k : ℝ) ^ (-1 : ℝ)) := by
    exact mul_le_mul_of_nonneg_right hss (Real.rpow_nonneg hk0.le _)
  have h2 : singularSeries (k * N) * ((k : ℝ) ^ (-1 : ℝ))
      ≤ singularSeries (k * N) * ((k : ℝ) ^ (-w.re)) :=
    mul_le_mul_of_nonneg_left hmono hss0
  linarith

/-- The density series defining `SN` is not summable when `Re w ≤ 1`.
This is the mathematical content behind the vacuity warning: `singularSeries (kN) ≥ 2C₂ > 0`,
so the terms dominate `2C₂ / k` on `Re w ≤ 1`. -/
theorem not_summable_SN_of_re_le_one {N : ℕ} {w : ℂ} (hw : w.re ≤ 1) :
    ¬ Summable (fun k : ℕ =>
      if k = 0 then (0 : ℂ) else (singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w))) := by
  intro hsum
  have hnormsum : Summable (fun k : ℕ =>
      ‖(if k = 0 then (0 : ℂ) else (singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w)))‖) :=
    hsum.norm
  have hcomp : Summable (fun k : ℕ => (2 * twinPrimeConstant) * ((k : ℝ) ^ (-1 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hnormsum
    · have hc : (0 : ℝ) < 2 * twinPrimeConstant := by
        have := twinPrimeConstant_pos; linarith
      exact mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    · rcases Nat.eq_zero_or_pos k with hk0 | hk
      · subst hk0
        simp
      · have hk1 : 1 ≤ k := hk
        rw [show (if k = 0 then (0 : ℂ) else (singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w)))
            = (singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w)) by
          simp [show k ≠ 0 by omega]]
        exact norm_SN_term_ge hw hk1
  have hc : (0 : ℝ) < 2 * twinPrimeConstant := by
    have := twinPrimeConstant_pos; linarith
  have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ (-1 : ℝ))) := by
    have := hcomp.mul_left ((2 * twinPrimeConstant)⁻¹)
    refine this.congr (fun k => ?_)
    rw [inv_mul_cancel_left₀ (ne_of_gt hc)]
  have hnot : ¬ Summable (fun k : ℕ => ((k : ℝ) ^ (-1 : ℝ))) :=
    by
      rw [Real.summable_nat_rpow]
      norm_num
  exact hnot hbase

/-- `SN` vanishes where the density series is not summable: `Re w ≤ 1`. -/
theorem SN_eq_zero_of_re_le_one {N : ℕ} {w : ℂ} (hw : w.re ≤ 1) : SN N w = 0 := by
  unfold SN
  rw [tsum_eq_zero_of_not_summable]
  exact not_summable_SN_of_re_le_one hw

/-- On the region `Re(s+z) ≤ 1` the current definition of `K_N` is zero. -/
theorem KN_eq_zero_of_re_le_one {N : ℕ} {s z : ℂ} (h : (s + z).re ≤ 1) :
    KN N s z = 0 := by
  unfold KN
  rw [SN_eq_zero_of_re_le_one h]
  ring

/-- On each pair of contour lines with `σ + τ ≤ 1` the K-block kernel vanishes. -/
theorem Kkernel_eq_zero_on_contour {N : ℕ} {σ τ t u : ℝ} (h : σ + τ ≤ 1) :
    Kkernel N (onLine σ t) (onLine τ u) = 0 := by
  unfold Kkernel
  have hre : ((onLine σ t) + (starRingEnd ℂ (onLine τ u))).re = σ + τ := by
    simp [onLine]
  rw [KN_eq_zero_of_re_le_one (by rw [hre]; exact h)]
  ring

end BandCollapse