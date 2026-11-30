import H0ModelSix
import MellinPow28

namespace BandCollapse

open MeasureTheory
open Filter
open scoped Topology

variable {φ : ℝ → ℂ} {M₆ : ℝ}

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
    (hf : Measurable f) (hB : ∀ y : ℝ, ‖f y‖ ≤ B)
    (hsup : ∀ y : ℝ, 4 / 3 < y → f y = 0) (hw : -1 < w.re) :
    IntegrableOn (fun y : ℝ => f y * (y : ℂ) ^ w) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ => f y * (y : ℂ) ^ w)
      (volume.restrict (Set.Ioc (0 : ℝ) (4 / 3))) :=
    ((hf.mul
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

/-! ### The derivative tower of `H0C` is measurable

`H0Deriv φ k = deriv^[k] (H0C φ)`.  For `k < 6` it is continuous (differentiable from the
tower), while `H0Deriv φ 6` is the derivative of the continuous function `H0Deriv φ 5`, hence
measurable by `measurable_deriv`. -/

/-- Measurability of the derivatives of `H0C`. -/
theorem PhiSix_measurable_H0Deriv (h : PhiSix φ M₆) {k : ℕ} (hk : k ≤ 6) :
    Measurable (H0Deriv φ k) := by
  by_cases h6 : k = 6
  · subst h6
    have hfun : H0Deriv φ 6 = deriv (H0Deriv φ 5) := by
      funext y
      exact (PhiSix_H0Deriv_succ h (by norm_num : 5 < 6) y).deriv.symm
    rw [hfun]
    exact measurable_deriv _
  · have hk6 : k < 6 := by omega
    exact (continuous_iff_continuousAt.mpr
      (fun y => (PhiSix_H0Deriv_succ h hk6 y).continuousAt)).measurable

/-- **One-step Mellin integration by parts for `H0C`.**

  `(s + k) · ∫₀^∞ H0C⁽ᵏ⁾(y) y^(s+k-1) dy = - ∫₀^∞ H0C⁽ᵏ⁺¹⁾(y) y^(s+k) dy`.

The boundary terms at `0` and `∞` vanish by `tendsto_mul_cpow_nhdsGT_zero` and
`tendsto_mul_cpow_atTop_zero`. -/
theorem mellin_H0C_ibp_step (h : PhiSix φ M₆) {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : k < 6) :
    (s + (((k : ℝ)) : ℂ)) *
        (∫ y in Set.Ioi (0 : ℝ), H0Deriv φ k y * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ) - 1))
      = -∫ y in Set.Ioi (0 : ℝ), H0Deriv φ (k + 1) y * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ)) := by
  have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt hk
  have hwpos : 0 < (s + (((k : ℝ)) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hw0 : (s + (((k : ℝ)) : ℂ)) ≠ 0 := by
    intro hzero
    have hzero' : (s + (((k : ℝ)) : ℂ)).re = 0 := by rw [hzero]; simp
    rw [Complex.add_re, Complex.ofReal_re] at hzero'
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hw1 : -1 < (s + (((k : ℝ)) : ℂ) - 1).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re]
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  obtain ⟨Bk, hBk⟩ := PhiSix_H0Deriv_bound h (k := k) (by omega)
  obtain ⟨Bk1, hBk1⟩ := PhiSix_H0Deriv_bound h (k := k + 1) (by omega)
  have hmeas_k : Measurable (fun y : ℝ => H0Deriv φ k y) := PhiSix_measurable_H0Deriv h (by omega)
  have hmeas_k1 : Measurable (fun y : ℝ => H0Deriv φ (k + 1) y) :=
    PhiSix_measurable_H0Deriv h (by omega)
  have hI1 : IntegrableOn (fun y : ℝ => H0Deriv φ k y * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ) - 1))
      (Set.Ioi 0) :=
    integrableOn_mul_cpow_of_bounded_supported hmeas_k hBk
      (fun y hy => PhiSix_H0Deriv_eq_zero_of_gt h (by omega) hy) hw1
  have hI2 : IntegrableOn (fun y : ℝ => H0Deriv φ (k + 1) y * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ)))
      (Set.Ioi 0) :=
    integrableOn_mul_cpow_of_bounded_supported hmeas_k1 hBk1
      (fun y hy => PhiSix_H0Deriv_eq_zero_of_gt h (by omega) hy) (by
        rw [Complex.add_re, Complex.ofReal_re]
        have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith)
  have hI1' : Integrable (fun y : ℝ => H0Deriv φ k y * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ) - 1))
      (volume.restrict (Set.Ioi 0)) := hI1
  have huv' : IntegrableOn
      (fun y : ℝ => H0Deriv φ k y * ((s + (((k : ℝ)) : ℂ)) * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ) - 1)))
      (Set.Ioi 0) := by
    rw [show (fun y : ℝ => H0Deriv φ k y * ((s + (((k : ℝ)) : ℂ)) * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ) - 1)))
        = fun y => (s + (((k : ℝ)) : ℂ)) * (H0Deriv φ k y * (y : ℂ) ^ (s + (((k : ℝ)) : ℂ) - 1))
        from funext (fun y => by ring)]
    exact hI1'.const_mul (s + (((k : ℝ)) : ℂ))
  have hcontk : Continuous (H0Deriv φ k) := continuous_iff_continuousAt.mpr
    (fun y => (PhiSix_H0Deriv_succ h hk y).continuousAt)
  have hkey := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ))
    (u := fun y : ℝ => H0Deriv φ k y) (u' := fun y : ℝ => H0Deriv φ (k + 1) y)
    (v := fun y : ℝ => (y : ℂ) ^ (s + (((k : ℝ)) : ℂ)))
    (v' := fun y : ℝ => (s + (((k : ℝ)) : ℂ)) * (y : ℂ) ^ ((s + (((k : ℝ)) : ℂ)) - 1))
    (a' := 0) (b' := 0)
    (fun y _ => PhiSix_H0Deriv_succ h hk y)
    (fun y hy => hasDerivAt_ofReal_cpow_real (ne_of_gt hy) hw0)
    huv' hI2
    (tendsto_mul_cpow_nhdsGT_zero (f := fun y : ℝ => H0Deriv φ k y) (w := s + (((k : ℝ)) : ℂ))
      hcontk.continuousAt hwpos)
    (tendsto_mul_cpow_atTop_zero
      (fun y hy => PhiSix_H0Deriv_eq_zero_of_gt h (by omega) hy))
  rw [show (∫ y in Set.Ioi (0 : ℝ),
        H0Deriv φ k y * ((s + (((k : ℝ)) : ℂ)) * (y : ℂ) ^ ((s + (((k : ℝ)) : ℂ)) - 1)))
      = (s + (((k : ℝ)) : ℂ)) *
        (∫ y in Set.Ioi (0 : ℝ), H0Deriv φ k y * (y : ℂ) ^ ((s + (((k : ℝ)) : ℂ)) - 1)) from by
    rw [show (fun y : ℝ => H0Deriv φ k y * ((s + (((k : ℝ)) : ℂ)) * (y : ℂ) ^ ((s + (((k : ℝ)) : ℂ)) - 1)))
        = fun y => (s + (((k : ℝ)) : ℂ)) * (H0Deriv φ k y * (y : ℂ) ^ ((s + (((k : ℝ)) : ℂ)) - 1))
        from funext (fun y => by ring)]
    exact MeasureTheory.integral_const_mul _ _] at hkey
  rw [hkey]
  ring

end BandCollapse