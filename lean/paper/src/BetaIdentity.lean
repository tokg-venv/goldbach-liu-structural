import Beta
import Mathlib

/-!
# Li--Liu Lemma 4.1, equation (4.2): the three Beta identities

From the primary source (`docs/refs/LiLiu-conditional-Goldbach-2026-11.txt`,
line 1027).  For `h > 0`, `Re s, Re z < 1/2` and `Re (s + z) > 0`, with
`w = s + z`, the following converge absolutely:

    int_0^inf x^(-1/2-s) (x+h)^(-1/2-z) dx = h^(-w) B(1/2-s, w),
    int_0^inf x^(-1/2-z) (x+h)^(-1/2-s) dx = h^(-w) B(1/2-z, w),
    int_0^h   x^(-1/2-s) (h-x)^(-1/2-z) dx = h^(-w) B(1/2-s, 1/2-z).

The paper proves them by the substitutions `x = ht/(1-t)` and `x = ht`, which
reduce each to the Beta integral.  The third is Mathlib's
`Complex.betaIntegral_scaled` up to rewriting the exponents, and is proved
here.  The first two are integrals over `(0, inf)`, needing the Moebius
substitution on an improper integral; they are not proved yet.
-/

open MeasureTheory

namespace BandCollapse

/-- **The third Beta identity of (4.2).**  The integral over `(0,h)` is
`h^(-w) B(1/2-s, 1/2-z)`. -/
theorem beta_identity_third {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in (0 : ℝ)..h, (x : ℂ) ^ (-(1 / 2) - s) * ((h : ℂ) - x) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) * Complex.betaIntegral (1 / 2 - s) (1 / 2 - z) := by
  have e1 : (-(1 / 2) - s : ℂ) = (1 / 2 - s) - 1 := by ring
  have e2 : (-(1 / 2) - z : ℂ) = (1 / 2 - z) - 1 := by ring
  rw [e1, e2, Complex.betaIntegral_scaled (1 / 2 - s) (1 / 2 - z) hh]
  congr 1
  ring


/-- Moebius substitution for the first improper Beta integral.  With
f t = h t / (1 - t), the change of variables x = f t maps (0, 1) onto (0, +inf). -/
theorem beta_first_mobius (s z : ℂ) {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (-(1 / 2) - s) * ((x + h : ℝ) : ℂ) ^ (-(1 / 2) - z))
      = ∫ t in Set.Ioo (0 : ℝ) 1,
          (|h / (1 - t) ^ 2| : ℝ) •
            (((h * t / (1 - t) : ℝ) : ℂ) ^ (-(1 / 2) - s)
              * (((h * t / (1 - t) + h : ℝ) : ℂ) ^ (-(1 / 2) - z))) := by
  let f : ℝ → ℝ := fun t => h * t / (1 - t)
  let fp : ℝ → ℝ := fun t => h / (1 - t) ^ 2
  let g : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (-(1 / 2) - s) * ((u + h : ℝ) : ℂ) ^ (-(1 / 2) - z)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (fp t) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have ht1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd : HasDerivAt (fun t : ℝ => h * t / (1 - t)) (h / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun t : ℝ => h * t) h t := by
        simpa using (hasDerivAt_id t).const_mul h
      have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have hbase := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        convert hbase using 1
        · ext s
          rfl
        · norm_num
      have hq := hnum.div hden ht1
      convert hq using 1
      field_simp
      ring
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    have ha1 : (1 : ℝ) - a ≠ 0 := by linarith [ha.2]
    have hb1 : (1 : ℝ) - b ≠ 0 := by linarith [hb.2]
    simp only [f] at hab
    field_simp [ha1, hb1] at hab
    nlinarith
  have himage : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos (mul_pos hh ht.1) (by linarith [ht.2])
    · intro hu
      have hu0 : (0 : ℝ) < u := hu
      have hden : u + h ≠ 0 := by positivity
      refine ⟨u / (u + h), ?_, ?_⟩
      · constructor
        · exact div_pos hu0 (by positivity)
        · rw [div_lt_one (by positivity)]
          linarith
      · simp only [f]
        field_simp [hden, hh.ne']
        ring
  have hcv := integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo hderiv hinj g
  rw [himage] at hcv
  simpa [g, f, fp] using hcv


/-- For a positive real base, a complex power is the exponential of
log(r) * y. -/
lemma beta_ofReal_cpow_eq_exp {r : ℝ} (hr : 0 < r) (y : ℂ) :
    ((r : ℂ)) ^ y = Complex.exp ((Real.log r : ℂ) * y) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne')]
  congr 1
  have hlog : Complex.log (r : ℂ) = ↑(Real.log r) := by
    simpa using (Complex.log_ofReal_mul (r := r) hr (x := (1 : ℂ)) one_ne_zero)
  rw [hlog]

/-- A positive real number is the exponential of its logarithm (as a complex number). -/
lemma beta_ofReal_eq_exp_log {r : ℝ} (hr : 0 < r) :
    (r : ℂ) = Complex.exp ↑(Real.log r) := by
  have h := Real.exp_log hr
  calc
    (r : ℂ) = ((Real.exp (Real.log r) : ℝ) : ℂ) := by rw [h]
    _ = Complex.exp ↑(Real.log r) := Complex.ofReal_exp _


/-- Pointwise complex-power simplification behind the first Beta identity. -/
private lemma beta_first_pointwise {s z : ℂ} {h t : ℝ} (hh : 0 < h)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (|h / (1 - t) ^ 2| : ℝ) •
      (((h * t / (1 - t) : ℝ) : ℂ) ^ (-(1 / 2) - s)
        * (((h * t / (1 - t) + h : ℝ) : ℂ) ^ (-(1 / 2) - z)))
    = (h : ℂ) ^ (-(s + z)) *
        ((t : ℂ) ^ (-(1 / 2) - s) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1)) := by
  have h1 : (0 : ℝ) < 1 - t := by linarith
  have hdiv1 : (h * t / (1 - t) : ℝ) = h * (t * (1 - t)⁻¹) := by
    field_simp
  have hdiv2 : (h * (t * (1 - t)⁻¹) + h : ℝ) = h * (1 - t)⁻¹ := by
    field_simp
    ring
  have habs : (|h / (1 - t) ^ 2| : ℝ) = h * ((1 - t) ^ 2)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    field_simp
  have hlog0 : Real.log (h * ((1 - t) ^ 2)⁻¹) = Real.log h - 2 * Real.log (1 - t) := by
    rw [Real.log_mul hh.ne' (inv_ne_zero (pow_ne_zero 2 h1.ne')), Real.log_inv, Real.log_pow]
    ring
  have hlog1 : Real.log (h * (t * (1 - t)⁻¹)) = Real.log h + Real.log t - Real.log (1 - t) := by
    rw [Real.log_mul hh.ne' (mul_ne_zero ht0.ne' (inv_ne_zero h1.ne')),
      Real.log_mul ht0.ne' (inv_ne_zero h1.ne'), Real.log_inv]
    ring
  have hlog2 : Real.log (h * (1 - t)⁻¹) = Real.log h - Real.log (1 - t) := by
    rw [Real.log_mul hh.ne' (inv_ne_zero h1.ne'), Real.log_inv]
    ring
  rw [hdiv1, hdiv2, habs, Algebra.smul_def]
  have hscalar : (algebraMap ℝ ℂ) (h * ((1 - t) ^ 2)⁻¹)
      = Complex.exp ↑(Real.log (h * ((1 - t) ^ 2)⁻¹)) :=
    beta_ofReal_eq_exp_log (by positivity)
  conv_lhs => rw [hscalar]
  rw [beta_ofReal_cpow_eq_exp (by positivity : 0 < h * (t * (1 - t)⁻¹)) (-(1 / 2) - s),
    beta_ofReal_cpow_eq_exp (by positivity : 0 < h * (1 - t)⁻¹) (-(1 / 2) - z),
    beta_ofReal_cpow_eq_exp hh (-(s + z)),
    beta_ofReal_cpow_eq_exp ht0 (-(1 / 2) - s),
    beta_ofReal_cpow_eq_exp h1 (s + z - 1)]
  rw [hlog0, hlog1, hlog2]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- **The first Beta identity of (4.2).** -/
theorem beta_identity_first_improper {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (-(1 / 2) - s) * ((x + h : ℝ) : ℂ) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) * Complex.betaIntegral (1 / 2 - s) (s + z) := by
  rw [beta_first_mobius s z hh]
  have hpoint : Set.EqOn
      (fun t : ℝ => (|h / (1 - t) ^ 2| : ℝ) •
        (((h * t / (1 - t) : ℝ) : ℂ) ^ (-(1 / 2) - s)
          * (((h * t / (1 - t) + h : ℝ) : ℂ) ^ (-(1 / 2) - z))))
      (fun t : ℝ => (h : ℂ) ^ (-(s + z)) *
        ((t : ℂ) ^ (-(1 / 2) - s) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    exact beta_first_pointwise hh ht.1 ht.2
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  rw [show (1 / 2 - s) - 1 = -(1 / 2) - s by ring]
  change (t : ℂ) ^ (-(1 / 2) - s) * (((1 - t : ℝ)) : ℂ) ^ (s + z - 1)
      = (t : ℂ) ^ (-(1 / 2) - s) * ((1 : ℂ) - (t : ℂ)) ^ (s + z - 1)
  rw [show (1 : ℂ) - (t : ℂ) = (((1 - t : ℝ)) : ℂ) by push_cast; ring]


/-- **The second Beta identity of (4.2)** (the first with s and z exchanged). -/
theorem beta_identity_second_improper {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (-(1 / 2) - z) * ((x + h : ℝ) : ℂ) ^ (-(1 / 2) - s))
      = (h : ℂ) ^ (-(s + z)) * Complex.betaIntegral (1 / 2 - z) (s + z) := by
  have h := beta_identity_first_improper (s := z) (z := s) hh
  simpa [add_comm] using h


/-- Interval integrability of the Beta kernel: for Re u, Re v > 0, the kernel
t^(u-1) (1-t)^(v-1) is interval integrable on (0,1). -/
theorem intervalIntegrable_beta_kernel {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntervalIntegrable (fun t : ℝ =>
      (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1)) volume 0 1 := by
  have h := Complex.betaIntegral_convergent hu hv
  refine h.congr ?_
  intro x hx
  change (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)
      = (x : ℂ) ^ (u - 1) * (((1 - x : ℝ)) : ℂ) ^ (v - 1)
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]

end BandCollapse
