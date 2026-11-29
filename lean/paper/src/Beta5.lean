import Beta4
import Mathlib
import IntJ

/-!
# Li--Liu (4.2): the first two Beta identities, complete

Composing the substitution step of `Beta4` with the identification of the
residual integral as the Beta integral:

  int_{x>0} x^(-1/2-s) (x+h)^(-1/2-z) dx = h^(-(s+z)) B(1/2-s, s+z),
  int_{x>0} x^(-1/2-z) (x+h)^(-1/2-s) dx = h^(-(s+z)) B(1/2-z, s+z).

The residual integral is over the open interval `(0,1)` while Mathlib's
`betaIntegral` is the interval integral over `0..1`; the two agree because
`Ioo` and `Ioc` differ by one point, which is null. -/

open MeasureTheory

namespace BandCollapse

/-- The residual integral of (4.2) identity 1 is the Beta integral. -/
theorem beta_residual_first {s z : ℂ} :
    (∫ t in Set.Ioo (0:ℝ) 1,
        (t : ℂ) ^ (-(1 / 2) - s) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1))
      = Complex.betaIntegral (1 / 2 - s) (s + z) := by
  rw [Complex.betaIntegral]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  rw [show (-(1 / 2) - s : ℂ) = (1 / 2 - s) - 1 from by ring,
      show (s + z - 1 : ℂ) = (s + z) - 1 from by ring]
  congr 1
  push_cast
  ring

/-- The residual integral of (4.2) identity 2 is the Beta integral. -/
theorem beta_residual_second {s z : ℂ} :
    (∫ t in Set.Ioo (0:ℝ) 1,
        (t : ℂ) ^ (-(1 / 2) - z) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1))
      = Complex.betaIntegral (1 / 2 - z) (s + z) := by
  rw [Complex.betaIntegral]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  rw [show (-(1 / 2) - z : ℂ) = (1 / 2 - z) - 1 from by ring,
      show (s + z - 1 : ℂ) = (s + z) - 1 from by ring]
  congr 1
  push_cast
  ring

/-- **The first Beta identity of (4.2).** -/
theorem beta_identity_first {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0:ℝ),
        (x : ℂ) ^ (-(1 / 2) - s) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) * Complex.betaIntegral (1 / 2 - s) (s + z) := by
  rw [beta_substitution_first hh, beta_residual_first]

/-- **The second Beta identity of (4.2).** -/
theorem beta_identity_second {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0:ℝ),
        (x : ℂ) ^ (-(1 / 2) - z) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - s))
      = (h : ℂ) ^ (-(s + z)) * Complex.betaIntegral (1 / 2 - z) (s + z) := by
  rw [beta_substitution_second hh, beta_residual_second]


open MeasureTheory in
/-- **The convolution kernels of Lemma 7.2.**  `C0` is the positive-difference
convolution, `J0` the negative-sum one, and `cphi` the normalising constant. -/
noncomputable def C0 (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y)

open MeasureTheory in
noncomputable def J0 (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) y, φ u * φ (y - u)

open MeasureTheory in
noncomputable def cphi (φ : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) 1, φ u ^ 2

open MeasureTheory in
/-- **`J0 1 = cphi`**, the value quoted in (7.4).  It is the symmetry
`φ u = φ (1-u)` and nothing else: at `y = 1` the integrand is `φ u * φ (1-u)`, which is
`φ u ^ 2`. -/
theorem J0_one_eq_cphi {φ : ℝ → ℝ} (hφ : ∀ u, φ u = φ (1 - u)) :
    J0 φ 1 = cphi φ := by
  unfold J0 cphi
  refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
  rw [hφ u]
  ring

open MeasureTheory in
/-- `H0` is the combination `2 C0 - J0` of (7.4). -/
noncomputable def H0 (φ : ℝ → ℝ) (y : ℝ) : ℝ := 2 * C0 φ y - J0 φ y

open MeasureTheory in
/-- **(7.11), first part.**  With `φ` supported in `[1/3, 2/3]`, `C0` vanishes at every
`k >= 1`: if `φ u` and `φ (u+k)` were both nonzero, `u <= 2/3` and `u+k >= 4/3` at once.
-/
theorem C0_eq_zero_of_support {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) {k : ℝ} (hk : 1 ≤ k) :
    C0 φ k = 0 := by
  unfold C0
  have hzero : ∀ u : ℝ, φ u * φ (u + k) = 0 := by
    intro u
    by_cases h : φ u = 0
    · rw [h, zero_mul]
    · have h1 := hsupp u h
      have h2 : φ (u + k) = 0 := by
        by_contra hc
        have h3 := hsupp (u + k) hc
        linarith [h1.1, h3.2, hk]
      rw [h2, mul_zero]
  rw [show (∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + k))
      = ∫ u in Set.Ioi (0 : ℝ), (0 : ℝ) from
    setIntegral_congr_fun measurableSet_Ioi (fun u _ => hzero u)]
  simp

open MeasureTheory in
/-- **(7.11), second part.**  `J0` vanishes at every `k >= 2`: with `u` and `k-u` both
in the support `[1/3,2/3]`, `k = u + (k-u) <= 4/3`. -/
theorem J0_eq_zero_of_support {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) {k : ℝ} (hk : 2 ≤ k) :
    J0 φ k = 0 := by
  unfold J0
  have hzero : ∀ u : ℝ, φ u * φ (k - u) = 0 := by
    intro u
    by_cases h : φ u = 0
    · rw [h, zero_mul]
    · have h1 := hsupp u h
      have h2 : φ (k - u) = 0 := by
        by_contra hc
        have h3 := hsupp (k - u) hc
        linarith [h1.2, h3.2, hk]
      rw [h2, mul_zero]
  rw [show (∫ u in Set.Ioc (0 : ℝ) k, φ u * φ (k - u))
      = ∫ u in Set.Ioc (0 : ℝ) k, (0 : ℝ) from
    setIntegral_congr_fun measurableSet_Ioc (fun u _ => hzero u)]
  simp

open MeasureTheory in
/-- **(7.11), third part.**  `H0 1 = -cphi`: `C0 1 = 0` by support and `J0 1 = cphi` by
the symmetry. -/
theorem H0_one_eq_neg_cphi {φ : ℝ → ℝ} (hφ : ∀ u, φ u = φ (1 - u))
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    H0 φ 1 = -cphi φ := by
  unfold H0
  rw [C0_eq_zero_of_support hsupp (le_refl (1 : ℝ)), J0_one_eq_cphi hφ]
  ring

open MeasureTheory in
/-- **Support of `C0`.**  With `φ` supported in `[1/3,2/3]`, `C0` vanishes for `y > 1/3`:
`u >= 1/3` and `u+y <= 2/3` force `y <= 1/3`. -/
theorem C0_eq_zero_of_gt {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) {y : ℝ} (hy : 1/3 < y) :
    C0 φ y = 0 := by
  unfold C0
  have hzero : ∀ u : ℝ, φ u * φ (u + y) = 0 := by
    intro u
    by_cases h : φ u = 0
    · rw [h, zero_mul]
    · have h1 := hsupp u h
      have h2 : φ (u + y) = 0 := by
        by_contra hc
        have h3 := hsupp (u + y) hc
        linarith [h1.1, h3.2]
      rw [h2, mul_zero]
  rw [show (∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y))
      = ∫ u in Set.Ioi (0 : ℝ), (0 : ℝ) from
    setIntegral_congr_fun measurableSet_Ioi (fun u _ => hzero u)]
  simp

open MeasureTheory in
/-- **Support of `J0`, lower end.**  `J0` vanishes for `y < 2/3`. -/
theorem J0_eq_zero_of_lt {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) {y : ℝ} (hy : y < 2/3) :
    J0 φ y = 0 := by
  unfold J0
  have hzero : ∀ u : ℝ, φ u * φ (y - u) = 0 := by
    intro u
    by_cases h : φ u = 0
    · rw [h, zero_mul]
    · have h1 := hsupp u h
      have h2 : φ (y - u) = 0 := by
        by_contra hc
        have h3 := hsupp (y - u) hc
        linarith [h1.1, h3.1]
      rw [h2, mul_zero]
  rw [show (∫ u in Set.Ioc (0 : ℝ) y, φ u * φ (y - u))
      = ∫ u in Set.Ioc (0 : ℝ) y, (0 : ℝ) from
    setIntegral_congr_fun measurableSet_Ioc (fun u _ => hzero u)]
  simp

open MeasureTheory in
/-- **Support of `J0`, upper end.**  `J0` vanishes for `y > 4/3`. -/
theorem J0_eq_zero_of_gt {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) {y : ℝ} (hy : 4/3 < y) :
    J0 φ y = 0 := by
  unfold J0
  have hzero : ∀ u : ℝ, φ u * φ (y - u) = 0 := by
    intro u
    by_cases h : φ u = 0
    · rw [h, zero_mul]
    · have h1 := hsupp u h
      have h2 : φ (y - u) = 0 := by
        by_contra hc
        have h3 := hsupp (y - u) hc
        linarith [h1.2, h3.2]
      rw [h2, mul_zero]
  rw [show (∫ u in Set.Ioc (0 : ℝ) y, φ u * φ (y - u))
      = ∫ u in Set.Ioc (0 : ℝ) y, (0 : ℝ) from
    setIntegral_congr_fun measurableSet_Ioc (fun u _ => hzero u)]
  simp

open MeasureTheory in
/-- `a0` is `∫_0^∞ φ`, the constant in (7.10). -/
noncomputable def a0 (φ : ℝ → ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), φ u

open MeasureTheory in
/-- **`C0` as a full-line convolution.**  With `φ` supported in `[1/3,2/3]` the
restriction `u > 0` is free, so `C0 φ y = ∫ u, φ u * φ (u+y)` for every `y`. -/
theorem C0_eq_integral {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) (y : ℝ) :
    C0 φ y = ∫ u : ℝ, φ u * φ (u + y) := by
  unfold C0
  have hzero : ∀ u, u ∉ Set.Ioi (0 : ℝ) → φ u * φ (u + y) = 0 := by
    intro u hu
    simp only [Set.mem_Ioi, not_lt] at hu
    have h1 : φ u = 0 := by
      by_contra hc
      have := hsupp u hc
      linarith [this.1]
    rw [h1, zero_mul]
  calc ∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y)
      = ∫ u, (Set.Ioi (0 : ℝ)).indicator (fun u => φ u * φ (u + y)) u := by
          rw [integral_indicator measurableSet_Ioi]
    _ = ∫ u, φ u * φ (u + y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
          by_cases hu : u ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem hu]
            show (0 : ℝ) = φ u * φ (u + y)
            rw [hzero u hu]

open MeasureTheory in
/-- **`J0` as a full-line convolution.**  Outside `0 < u < y` the integrand dies: `u <= 0`
kills `φ u`, and `u > y` kills `φ (y-u)`.  So the restricted integral is the full one. -/
theorem J0_eq_integral {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) (y : ℝ) :
    J0 φ y = ∫ u : ℝ, φ u * φ (y - u) := by
  unfold J0
  have hzero : ∀ u, u ∉ Set.Ioc (0 : ℝ) y → φ u * φ (y - u) = 0 := by
    intro u hu
    simp only [Set.mem_Ioc, not_and_or, not_lt] at hu
    rcases hu with h | h
    · have h1 : φ u = 0 := by
        by_contra hc
        have := hsupp u hc
        linarith [this.1]
      rw [h1, zero_mul]
    · have h1 : φ (y - u) = 0 := by
        by_contra hc
        have := hsupp (y - u) hc
        linarith [this.1]
      rw [h1, mul_zero]
  calc ∫ u in Set.Ioc (0 : ℝ) y, φ u * φ (y - u)
      = ∫ u, (Set.Ioc (0 : ℝ) y).indicator (fun u => φ u * φ (y - u)) u := by
          rw [integral_indicator measurableSet_Ioc]
    _ = ∫ u, φ u * φ (y - u) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
          by_cases hu : u ∈ Set.Ioc (0 : ℝ) y
          · rw [Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem hu]
            show (0 : ℝ) = φ u * φ (y - u)
            rw [hzero u hu]

open MeasureTheory in
/-- **`∫ φ = a0`.**  The support of `φ` lies in `(0,∞)`, so the full-line integral is the
half-line one. -/
theorem integral_phi_eq_a0 {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    ∫ u : ℝ, φ u = a0 φ := by
  unfold a0
  have hzero : ∀ u, u ∉ Set.Ioi (0 : ℝ) → φ u = 0 := by
    intro u hu
    simp only [Set.mem_Ioi, not_lt] at hu
    by_contra hc
    have := hsupp u hc
    linarith [this.1]
  calc ∫ u : ℝ, φ u
      = ∫ u, (Set.Ioi (0 : ℝ)).indicator φ u := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
        by_cases hu : u ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu]
          exact hzero u hu
    _ = ∫ u in Set.Ioi (0 : ℝ), φ u := by rw [integral_indicator measurableSet_Ioi]

open MeasureTheory in
/-- **(7.10), first identity.**  `∫_ℝ C0 = a0^2`, by Fubini and the translation
`v = u + y`.  Halving this by evenness gives the paper's `a0^2/2`. -/
theorem integral_C0 {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y)))) :
    ∫ y : ℝ, C0 φ y = (a0 φ) ^ 2 := by
  simp_rw [C0_eq_integral hsupp]
  rw [integral_integral_swap hint]
  have hinner : ∀ u : ℝ, ∫ y, φ u * φ (u + y) = φ u * a0 φ := by
    intro u
    rw [integral_const_mul, integral_comp_add_left_eq_self, integral_phi_eq_a0 hsupp]
  simp_rw [hinner]
  rw [integral_mul_const, integral_phi_eq_a0 hsupp]
  ring

open MeasureTheory in
/-- **(7.10), second identity.**  `∫_ℝ J0 = a0^2`, by Fubini and the translation
`v = y - u`.  Since `J0` is supported in `[2/3,4/3] ⊂ [0,∞)` this is already the
paper's `∫_0^∞ J0`. -/
theorem integral_J0 {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u)))) :
    ∫ y : ℝ, J0 φ y = (a0 φ) ^ 2 := by
  simp_rw [J0_eq_integral hsupp]
  rw [integral_integral_swap hint]
  have hinner : ∀ u : ℝ, ∫ y, φ u * φ (y - u) = φ u * a0 φ := by
    intro u
    rw [integral_const_mul, integral_comp_sub_left_eq_self, integral_phi_eq_a0 hsupp]
  simp_rw [hinner]
  rw [integral_mul_const, integral_phi_eq_a0 hsupp]
  ring
end BandCollapse