import MellinBound

namespace BandCollapse

open MeasureTheory

/-- **`z ↦ x^(z-1)` is continuous for fixed `x ≠ 0`.**  First brick of the continuity of
`mellin Φ` in `z`, which is what makes `t ↦ mellin Φ (η + i t)` measurable and hence the
(7.8) contour integral well posed. -/
theorem continuous_cpow_kernel {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun z : ℂ => (x : ℂ) ^ (z - 1)) :=
  (continuous_id.sub continuous_const).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hx))

/-- **`z ↦ x^(z-1) · Φ x` is continuous for fixed `x`.** -/
theorem continuous_cpow_kernel_mul {Φ : ℝ → ℂ} {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun z : ℂ => (x : ℂ) ^ (z - 1) * Φ x) :=
  (continuous_cpow_kernel hx).mul continuous_const

/-- **`z ↦ mellin Φ z` is continuous on every half-plane `Re z ≥ c` (`c > 0`).**

Move the integral onto `[1/3, 2/3]` with `mellin_eq_interval_ae` (where `t > 0`, so `t^(z-1)`
is continuous in `z`), then apply parametric dominated convergence with uniform bound
`t ↦ M · t^(c-1)`: on `t ≤ 2/3 ≤ 1` the map `t ↦ t^e` decreases in the exponent, so
`t^(Re z - 1) ≤ t^(c-1)` for `Re z ≥ c`.  This is what makes `t ↦ mellin Φ (η + i t)`
measurable, hence the (7.8) contour integral well posed. -/
theorem continuousOn_mellin {Φ : ℝ → ℂ} {c M : ℝ} (_hc : 0 < c)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) :
    ContinuousOn (fun z : ℂ => mellin Φ z) {z : ℂ | c ≤ z.re} := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hM 0)
  have key : Continuous (fun z : {z : ℂ // c ≤ z.re} =>
      ∫ x in (1 / 3 : ℝ)..(2 / 3), (x : ℂ) ^ ((z : ℂ) - 1) * Φ x) := by
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun (z : {z : ℂ // c ≤ z.re}) (x : ℝ) => (x : ℂ) ^ ((z : ℂ) - 1) * Φ x)
      (bound := fun x : ℝ => M * x ^ (c - 1))
      (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ)) ?_ ?_ ?_ ?_
    · intro z
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      intro t ht
      have ht' : (1 / 3 : ℝ) < t := by
        rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at ht
        exact ht.1
      have ht0 : (0 : ℝ) < t := lt_trans (by norm_num : (0 : ℝ) < 1 / 3) ht'
      exact ((Complex.continuousAt_ofReal_cpow_const t ((z : ℂ) - 1)
        (Or.inr (ne_of_gt ht0))).mul hcont.continuousAt).continuousWithinAt
    · intro z
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at ht
      have ht0 : (0 : ℝ) < t := lt_trans (by norm_num) ht.1
      have ht1 : t ≤ 1 := le_trans ht.2 (by norm_num)
      have hnorm : ‖(t : ℂ) ^ ((z : ℂ) - 1)‖ = t ^ ((z : ℂ).re - 1) :=
        Complex.norm_cpow_eq_rpow_re_of_pos ht0 _
      rw [norm_mul, hnorm]
      have hle : t ^ ((z : ℂ).re - 1) ≤ t ^ (c - 1) := by
        refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
        have : c ≤ (z : ℂ).re := z.2
        linarith
      calc t ^ ((z : ℂ).re - 1) * ‖Φ t‖ ≤ t ^ ((z : ℂ).re - 1) * M := by
            gcongr
            exact hM t
        _ ≤ t ^ (c - 1) * M := by gcongr
        _ = M * t ^ (c - 1) := by ring
    · refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      have ht0 : (0 : ℝ) < t := by
        rw [Set.uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at ht
        linarith [ht.1]
      exact ((continuousAt_id.rpow_const (p := c - 1) (Or.inl (ne_of_gt ht0))).const_mul M).continuousWithinAt
    · filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_trans (by norm_num) ht.1)
      exact (continuous_cpow_kernel_mul (Φ := Φ) ht0).comp continuous_subtype_val
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Set.domRestrict {z : ℂ | c ≤ z.re} (fun z : ℂ => mellin Φ z)
      = fun z : {z : ℂ // c ≤ z.re} =>
          ∫ x in (1 / 3 : ℝ)..(2 / 3), (x : ℂ) ^ ((z : ℂ) - 1) * Φ x := by
    funext z
    exact mellin_eq_interval_ae hsupp
  rw [heq]
  exact key

/-- **`t ↦ mellin Φ (η + i t)` is continuous**, hence measurable.  Composition of the
half-plane continuity from `continuousOn_mellin` with the affine map `t ↦ η + i t`, whose
image lies in `{c ≤ Re z}`.  This is what makes the (7.8) contour integral well posed. -/
theorem continuous_mellin_vertical {Φ : ℝ → ℂ} {c M η : ℝ} (hc : 0 < c)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) (hη : c ≤ η) :
    Continuous (fun t : ℝ => mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)) := by
  have hOn := continuousOn_mellin (Φ := Φ) hc hsupp hcont hM
  have hmap : Continuous (fun t : ℝ => ((η : ℂ) + (t : ℂ) * Complex.I)) := by
    continuity
  have hmem : ∀ t : ℝ, ((η : ℂ) + (t : ℂ) * Complex.I) ∈ {z : ℂ | c ≤ z.re} := by
    intro t
    show c ≤ ((η : ℂ) + (t : ℂ) * Complex.I).re
    simp
    exact hη
  exact hOn.comp_continuous hmap hmem

/-- **Measurability of the vertical slice**, the form the integrability lemmas consume. -/
theorem aestronglyMeasurable_mellin_vertical {Φ : ℝ → ℂ} {c M η : ℝ} (hc : 0 < c)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) (hη : c ≤ η) :
    AEStronglyMeasurable (fun t : ℝ => mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)) volume :=
  (continuous_mellin_vertical hc hsupp hcont hM hη).aestronglyMeasurable

end BandCollapse
