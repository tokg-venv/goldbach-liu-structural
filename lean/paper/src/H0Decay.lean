import H0ModelSix
import MellinPow28

namespace BandCollapse

open MeasureTheory
open Filter
open scoped Topology

/-!
# Tools for (7.9): integration by parts on the half line `(0, ∞)`

The Mellin transform `Htilde0 φ s = ∫_{y>0} H0C φ y · y^(s-1) dy` is differentiated six
times by parts on `(0, ∞)`.  The boundary terms vanish because:

* at `y → 0+`, `H0C^(k)(y) · y^(s+k) → 0` since `Re s > 0` and the derivatives are
  continuous at `0`;
* at `y → ∞`, `H0C` (and all its derivatives) vanish once `y > 4/3`.

This file collects the analytic inputs: the derivative of `y ↦ y^w`, its limit `→ 0` at
`0+`, the corresponding boundary limits for the products, and the integrability of the
integrands on `(0, ∞)`. -/

/-- `y ↦ (y : ℂ) ^ w` is real-differentiable at `y ≠ 0` with derivative
`w * y^(w-1)`. -/
theorem hasDerivAt_ofReal_cpow_real {y : ℝ} (hy : y ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ w) (w * (y : ℂ) ^ (w - 1)) y :=
  hasDerivAt_ofReal_cpow_const hy hw

/-- `y ↦ (y : ℂ) ^ w` tends to `0` as `y → 0+` when `0 < Re w`. -/
theorem tendsto_ofReal_cpow_nhdsGT_zero {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ w) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun y : ℝ => y ^ w.re) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ (-(w.re))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have h2 : Tendsto (fun y : ℝ => (y ^ (-(w.re)))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      h1.inv_tendsto_atTop
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.rpow_neg hy.le, inv_inv]
  refine hreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (Complex.norm_cpow_eq_rpow_re_of_pos hy w).symm

/-- Boundary limit at `0+`: if `f` is continuous at `0`, then `f y · y^w → 0` as `y → 0+`
when `0 < Re w`. -/
theorem tendsto_mul_cpow_nhdsGT_zero {f : ℝ → ℂ} {w : ℂ} (hf : ContinuousAt f 0)
    (hw : 0 < w.re) :
    Tendsto (fun y : ℝ => f y * (y : ℂ) ^ w) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := h1.mul (tendsto_ofReal_cpow_nhdsGT_zero hw)
  simpa using h2

/-- Boundary limit at `+∞`: if `f` vanishes beyond `4/3`, then `f y · y^w → 0` at `+∞`. -/
theorem tendsto_mul_cpow_atTop_zero {f : ℝ → ℂ} {w : ℂ}
    (hsup : ∀ y : ℝ, 4 / 3 < y → f y = 0) :
    Tendsto (fun y : ℝ => f y * (y : ℂ) ^ w) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (4 / 3 : ℝ)] with y hy
  rw [hsup y hy, zero_mul]

/-- Integrability on `(0, ∞)` of `f y · y^w`, for `f` bounded, supported on `[-1/3, 4/3]`,
and `-1 < Re w`. -/
theorem integrableOn_mul_cpow_of_bounded_supported {f : ℝ → ℂ} {w : ℂ} {B : ℝ}
    (hf : Continuous f) (hB : ∀ y : ℝ, ‖f y‖ ≤ B)
    (hsup : ∀ y : ℝ, 4 / 3 < y → f y = 0) (hw : -1 < w.re) :
    IntegrableOn (fun y : ℝ => f y * (y : ℂ) ^ w) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ => f y * (y : ℂ) ^ w)
      (volume.restrict (Set.Ioc (0 : ℝ) (4 / 3))) :=
    ((hf.measurable.mul
      (measurable_cpow_comp Complex.measurable_ofReal measurable_const))).aestronglyMeasurable
  have hIoc : IntegrableOn (fun y : ℝ => f y * (y : ℂ) ^ w) (Set.Ioc (0 : ℝ) (4 / 3)) := by
    have hbase : IntegrableOn (fun y : ℝ => y ^ w.re) (Set.Ioc (0 : ℝ) (4 / 3)) := by
      have h1 : IntervalIntegrable (fun y : ℝ => y ^ w.re) volume 0 (4 / 3) :=
        intervalIntegral.intervalIntegrable_rpow' hw
      have h2 := intervalIntegrable_iff.mp h1
      rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 3)] at h2
    have hg : Integrable (fun y : ℝ => (max B 0) * y ^ w.re)
        (volume.restrict (Set.Ioc (0 : ℝ) (4 / 3))) :=
      hbase.const_mul (max B 0)
    refine Integrable.mono' hg hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1 w]
    exact mul_le_mul_of_nonneg_right (le_trans (hB y) (le_max_left _ _))
      (Real.rpow_nonneg hy.1.le _)
  refine IntegrableOn.of_forall_sdiff_eq_zero hIoc measurableSet_Ioi ?_
  intro y hy
  rcases hy with ⟨hy0, hyn⟩
  have hy4 : 4 / 3 < y := by
    by_contra h
    exact hyn ⟨hy0, not_lt.mp h⟩
  rw [hsup y hy4, zero_mul]

end BandCollapse