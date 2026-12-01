import Mathlib

/-!
# Half-line Beta integrals (Möbius substitution) and modulus bound

Candidate PR for `Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean`.

## Main results

* `Complex.norm_betaIntegral_le`: for `0 < u.re` and `0 < v.re`,
  `‖betaIntegral u v‖ ≤ ∫ x in (0 : ℝ)..1, x ^ (u.re - 1) * (1 - x) ^ (v.re - 1)`.
* `Complex.betaIntegral_eq_integral_Ioi`:
  `∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * (1 + (x : ℂ)) ^ (-(u + v)) = betaIntegral u v`.
* `Complex.betaIntegral_eq_integral_Ioi_scaled`: for `0 < r`,
  `∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * ((r : ℂ) + (x : ℂ)) ^ (-(u + v)) = (r : ℂ) ^ (-v) * betaIntegral u v`.
-/

open MeasureTheory

namespace Complex

private lemma mobius_injOn {r : ℝ} (hr : 0 < r) :
    Set.InjOn (fun t : ℝ => r * t / (1 - t)) (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha1 : (0 : ℝ) < 1 - a := by linarith [ha.2]
  have hb1 : (0 : ℝ) < 1 - b := by linarith [hb.2]
  field_simp at hab
  nlinarith

private lemma mobius_image_Ioo {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => r * t / (1 - t)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos (mul_pos hr ht.1) (by linarith [ht.2])
  · intro hx
    have hx' : (0 : ℝ) < x := hx
    have hpos : (0 : ℝ) < r + x := by linarith
    refine ⟨x / (r + x), ⟨div_pos hx' hpos, (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
    show r * (x / (r + x)) / (1 - x / (r + x)) = x
    have h1 : (1 : ℝ) - x / (r + x) = r / (r + x) := by field_simp; ring
    rw [h1]
    field_simp

private lemma hasDerivAt_mobius {r t : ℝ} (hne : (1 : ℝ) - t ≠ 0) :
    HasDerivAt (fun t : ℝ => r * t / (1 - t)) (r / (1 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => r * t) r t := by
    simpa using (hasDerivAt_id t).const_mul r
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  convert h1.div h2 hne using 1
  field_simp
  ring

private lemma integral_Ioi_eq_mobius {r : ℝ} (hr : 0 < r) (g : ℝ → ℂ) :
    ∫ x in Set.Ioi (0 : ℝ), g x
      = ∫ t in Set.Ioo (0 : ℝ) 1, ((r / (1 - t) ^ 2 : ℝ) : ℂ) * g (r * t / (1 - t)) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => r * t / (1 - t)) (r / (1 - t) ^ 2) (Set.Ioo (0 : ℝ) 1) t :=
    fun _ ht => (hasDerivAt_mobius (by linarith [ht.2])).hasDerivWithinAt
  rw [← mobius_image_Ioo hr,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv (mobius_injOn hr) g]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have h1 : (0 : ℝ) < 1 - t := by linarith [ht.2]
  rw [abs_of_pos (by positivity : (0 : ℝ) < r / (1 - t) ^ 2)]
  rfl

private lemma ofReal_cpow_eq_exp {q : ℝ} (hq : 0 < q) (w : ℂ) :
    (q : ℂ) ^ w = exp (((Real.log q : ℝ) : ℂ) * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'), ← ofReal_log hq.le]

/-- **Modulus bound for `Complex.betaIntegral`:** for `0 < u.re` and `0 < v.re`,
`‖betaIntegral u v‖ ≤ ∫ x in (0 : ℝ)..1, x ^ (u.re - 1) * (1 - x) ^ (v.re - 1)`. -/
theorem norm_betaIntegral_le {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖betaIntegral u v‖ ≤ ∫ x in (0 : ℝ)..1, x ^ (u.re - 1) * (1 - x) ^ (v.re - 1) := by
  let K : ℝ → ℂ := fun x => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := K) (a := (0 : ℝ)) (b := 1) (by norm_num)
  have _ := hu; have _ := hv
  refine le_trans h (le_of_eq ?_)
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ∉ ({0, 1} : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    have hset : {x : ℝ | ¬ x ∉ ({0, 1} : Set ℝ)} = ({0, 1} : Set ℝ) := by
      ext x; by_cases hx : x = 0 <;> simp [hx]
    rw [hset]
    exact ((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton 1)).measure_zero volume
  filter_upwards [hne] with x hx hxc
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hxc
  have hx0 : (0 : ℝ) < x := hxc.1
  have hx1 : x ≠ 1 := fun h => hx (by simp [h])
  have hx2 : (0 : ℝ) < 1 - x := by
    rcases lt_or_eq_of_le hxc.2 with h | h
    · linarith
    · exact absurd h hx1
  show ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖ = x ^ (u.re - 1) * (1 - x) ^ (v.re - 1)
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hx0, norm_cpow_eq_rpow_re_of_pos hx2]
  simp

/-- **Scaled half-line Beta integral:** for `r > 0`,
`∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * ((r : ℂ) + (x : ℂ)) ^ (-(u + v)) = (r : ℂ) ^ (-v) * betaIntegral u v`. -/
theorem betaIntegral_eq_integral_Ioi_scaled (u v : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * ((r : ℂ) + (x : ℂ)) ^ (-(u + v))
      = (r : ℂ) ^ (-v) * betaIntegral u v := by
  rw [integral_Ioi_eq_mobius hr]
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ((r / (1 - t) ^ 2 : ℝ) : ℂ) *
        (((r * t / (1 - t) : ℝ) : ℂ) ^ (u - 1) *
          ((r : ℂ) + ((r * t / (1 - t) : ℝ) : ℂ)) ^ (-(u + v)))
      = (r : ℂ) ^ (-v) * ((t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht.1
    have h1 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have hx : (0 : ℝ) < r * t / (1 - t) := by positivity
    have hq : (0 : ℝ) < r / (1 - t) := by positivity
    have hrx : (r : ℂ) + ((r * t / (1 - t) : ℝ) : ℂ) = ((r / (1 - t) : ℝ) : ℂ) := by
      rw [← ofReal_add]
      congr 1
      field_simp
      ring
    rw [hrx, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring]
    have hJ : ((r / (1 - t) ^ 2 : ℝ) : ℂ) =
        exp (((Real.log r - 2 * Real.log (1 - t) : ℝ)) : ℂ) := by
      have hreal : r / (1 - t) ^ 2 = Real.exp (Real.log r - 2 * Real.log (1 - t)) := by
        rw [Real.exp_sub, Real.exp_log hr]
        have hsq : Real.exp (2 * Real.log (1 - t)) = (1 - t) ^ 2 := by
          rw [show (2 : ℝ) * Real.log (1 - t) = Real.log ((1 - t) ^ 2) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
        rw [hsq]
      rw [hreal, ofReal_exp]
    rw [hJ, ofReal_cpow_eq_exp hx, ofReal_cpow_eq_exp hq, ofReal_cpow_eq_exp hr,
      ofReal_cpow_eq_exp ht.1, ofReal_cpow_eq_exp h1,
      Real.log_div (by positivity) h1.ne', Real.log_mul hr.ne' ht.1.ne',
      Real.log_div hr.ne' h1.ne',
      ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

/-- **Half-line Beta integral:**
`∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * (1 + (x : ℂ)) ^ (-(u + v)) = betaIntegral u v`. -/
theorem betaIntegral_eq_integral_Ioi (u v : ℂ) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * (1 + (x : ℂ)) ^ (-(u + v))
      = betaIntegral u v := by
  have h := betaIntegral_eq_integral_Ioi_scaled u v zero_lt_one
  simpa using h

end Complex
