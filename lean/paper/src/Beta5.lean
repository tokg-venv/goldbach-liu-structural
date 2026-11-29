import Beta4
import Mathlib
import Mobius2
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

open MeasureTheory in
/-- **`C0` is even.**  `C0 (-y) = ∫ u, φ u * φ (u-y)`, and substituting `u = y + v` turns
it into `∫ v, φ (y+v) * φ v = ∫ v, φ v * φ (v+y) = C0 y`. -/
theorem C0_neg {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3)) (y : ℝ) :
    C0 φ (-y) = C0 φ y := by
  rw [C0_eq_integral hsupp, C0_eq_integral hsupp]
  have h1 : (∫ u : ℝ, φ u * φ (u + (-y))) = ∫ u : ℝ, φ u * φ (u - y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    show φ u * φ (u + -y) = φ u * φ (u - y)
    rw [← sub_eq_add_neg]
  rw [h1]
  calc ∫ u : ℝ, φ u * φ (u - y)
      = ∫ u : ℝ, φ (y + u) * φ u := by
          rw [← integral_comp_add_left_eq_self (fun u : ℝ => φ u * φ (u - y)) y]
          simp only [add_sub_cancel_left]
    _ = ∫ u : ℝ, φ u * φ (u + y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
          show φ (y + u) * φ u = φ u * φ (u + y)
          rw [add_comm y u, mul_comm]

open MeasureTheory in
/-- **(7.10), first identity, half line.**  `∫_0^∞ C0 = a0^2 / 2`.  Since `C0` is even,
`C0 y = C0 |y|`, and `∫_R f|x| = 2 ∫_0^∞ f`. -/
theorem integral_Ioi_C0 {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y)))) :
    ∫ y in Set.Ioi (0 : ℝ), C0 φ y = (a0 φ) ^ 2 / 2 := by
  have habs : ∀ y : ℝ, C0 φ |y| = C0 φ y := by
    intro y
    by_cases h : 0 ≤ y
    · rw [abs_of_nonneg h]
    · push_neg at h
      rw [abs_of_neg h]
      exact C0_neg hsupp y
  have hcongr : (∫ y : ℝ, C0 φ |y|) = ∫ y : ℝ, C0 φ y := by
    refine integral_congr_ae (Filter.Eventually.of_forall habs)
  calc ∫ y in Set.Ioi (0 : ℝ), C0 φ y
      = (1 / 2) * (2 * ∫ y in Set.Ioi (0 : ℝ), C0 φ y) := by ring
    _ = (1 / 2) * ∫ y : ℝ, C0 φ |y| := by rw [integral_comp_abs]
    _ = (1 / 2) * ∫ y : ℝ, C0 φ y := by rw [hcongr]
    _ = (a0 φ) ^ 2 / 2 := by rw [integral_C0 hsupp hint]; ring

open MeasureTheory in
/-- **(7.10), second identity, half line.**  `∫_0^∞ J0 = a0^2`.  `J0` vanishes below
`2/3`, so its integral over `(0,∞)` is the whole-line one. -/
theorem integral_Ioi_J0 {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u)))) :
    ∫ y in Set.Ioi (0 : ℝ), J0 φ y = (a0 φ) ^ 2 := by
  have hzero : ∀ y, y ∉ Set.Ioi (0 : ℝ) → J0 φ y = 0 := by
    intro y hy
    simp only [Set.mem_Ioi, not_lt] at hy
    exact J0_eq_zero_of_lt hsupp (by linarith : y < 2 / 3)
  have hind : (∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator (J0 φ) y) = ∫ y : ℝ, J0 φ y := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact (hzero y hy).symm
  calc ∫ y in Set.Ioi (0 : ℝ), J0 φ y
      = ∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator (J0 φ) y := by
          rw [integral_indicator measurableSet_Ioi]
    _ = ∫ y : ℝ, J0 φ y := hind
    _ = (a0 φ) ^ 2 := integral_J0 hsupp hint

open MeasureTheory in
/-- **(7.10), third identity.**  `∫_0^∞ H0 = 2 ∫ C0 - ∫ J0 = 0`.  In Mellin language
this is `Htilde_0(1) = 0`, which is what makes the pole at `w = 1` removable in
`S_N(w) Htilde_0(w)`. -/
theorem integral_Ioi_H0 {φ : ℝ → ℝ}
    (hsupp : ∀ u, φ u ≠ 0 → u ∈ Set.Icc (1/3 : ℝ) (2/3))
    (hintC : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y))))
    (hintJ : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u))))
    (hC : IntegrableOn (C0 φ) (Set.Ioi (0 : ℝ)))
    (hJ : IntegrableOn (J0 φ) (Set.Ioi (0 : ℝ))) :
    ∫ y in Set.Ioi (0 : ℝ), H0 φ y = 0 := by
  unfold H0
  rw [integral_sub (hC.const_mul 2) hJ, integral_const_mul,
    integral_Ioi_C0 hsupp hintC, integral_Ioi_J0 hsupp hintJ]
  ring

open MeasureTheory in
/-- **(7.7), first identity.**  For `r > 0`,

  ∫_0^r u^(-1/2-s) (r-u)^(w-1) du = r^(w-1/2-s) B(1/2-s, w),

which is Euler's integral in the paper's normalisation.  It is Mathlib's
`Complex.betaIntegral_scaled` after renaming the exponents: its `s` is our `1/2-S`, its
`t` is our `W`, and `(1/2-S) - 1 = -1/2-S`. -/
theorem beta_segment (r : ℝ) (hr : 0 < r) (S W : ℂ) :
    ∫ x in (0 : ℝ)..r, (x : ℂ) ^ (-(1 / 2) - S) * ((r : ℂ) - x) ^ (W - 1)
      = (r : ℂ) ^ (W - 1 / 2 - S) * Complex.betaIntegral (1 / 2 - S) W := by
  have h := Complex.betaIntegral_scaled (1 / 2 - S) W hr
  have h1 : (1 / 2 - S) - 1 = -(1 / 2) - S := by ring
  have h2 : (1 / 2 - S) + W - 1 = W - 1 / 2 - S := by ring
  rw [h1, h2] at h
  exact h

open MeasureTheory in
/-- **(7.7), first identity, in Gamma form.**  `B(1/2-s, w) = Γ(1/2-s)Γ(w)/Γ(1/2-s+w)`.
-/
theorem beta_segment_gamma (r : ℝ) (hr : 0 < r) (S W : ℂ)
    (hS : 0 < (1 / 2 - S).re) (hW : 0 < W.re) :
    ∫ x in (0 : ℝ)..r, (x : ℂ) ^ (-(1 / 2) - S) * ((r : ℂ) - x) ^ (W - 1)
      = (r : ℂ) ^ (W - 1 / 2 - S)
        * (Complex.Gamma (1 / 2 - S) * Complex.Gamma W / Complex.Gamma (1 / 2 - S + W)) :=
by
  rw [beta_segment r hr S W, Complex.betaIntegral_eq_Gamma_mul_div (1 / 2 - S) W hS hW]

open MeasureTheory in
/-- **Affine scaling of the (7.7) integrand.**  For `r > 0` and `x > 0`,

  (r x)^(-1/2-S) (r x + r)^(W-1) * r = r^(W-1/2-S) * (x^(-1/2-S) (1+x)^(W-1)),

which is the pointwise content of the substitution `u = r x` in (7.7).  The two
factorisations are `Complex.mul_cpow_ofReal_nonneg`; the three `r`-powers combine through
`Complex.cpow_add`. -/
theorem integrand_scale {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (S W : ℂ) :
    (((r * x : ℝ)) : ℂ) ^ (-(1 / 2) - S) * (((r * x + r : ℝ)) : ℂ) ^ (W - 1) * (r : ℂ)
      = (r : ℂ) ^ (W - 1 / 2 - S)
        * ((x : ℂ) ^ (-(1 / 2) - S) * (((1 + x : ℝ)) : ℂ) ^ (W - 1)) := by
  have hr0 : (0 : ℝ) ≤ r := hr.le
  have hx1 : (0 : ℝ) ≤ 1 + x := by linarith
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have h1 : (((r * x : ℝ)) : ℂ) ^ (-(1 / 2) - S)
      = (r : ℂ) ^ (-(1 / 2) - S) * (x : ℂ) ^ (-(1 / 2) - S) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hr0 hx (-(1 / 2) - S)]
    push_cast
    rfl
  have h2 : (((r * x + r : ℝ)) : ℂ) = (r : ℂ) * (((1 + x : ℝ)) : ℂ) := by
    push_cast
    ring
  have h3 : ((r : ℂ) * (((1 + x : ℝ)) : ℂ)) ^ (W - 1)
      = (r : ℂ) ^ (W - 1) * (((1 + x : ℝ)) : ℂ) ^ (W - 1) :=
    Complex.mul_cpow_ofReal_nonneg hr0 hx1 (W - 1)
  have hA : ((-(1 / 2) - S) + (W - 1)) + 1 = W - 1 / 2 - S := by ring
  have hcomb : (r : ℂ) ^ (-(1 / 2) - S) * (r : ℂ) ^ (W - 1) * (r : ℂ)
      = (r : ℂ) ^ (W - 1 / 2 - S) := by
    have step1 : (r : ℂ) ^ (-(1 / 2) - S) * (r : ℂ) ^ (W - 1)
        = (r : ℂ) ^ ((-(1 / 2) - S) + (W - 1)) := (Complex.cpow_add _ _ hrne).symm
    rw [step1]
    have step2 : (r : ℂ) ^ ((-(1 / 2) - S) + (W - 1)) * (r : ℂ)
        = (r : ℂ) ^ (((-(1 / 2) - S) + (W - 1)) + 1) := by
      calc (r : ℂ) ^ ((-(1 / 2) - S) + (W - 1)) * (r : ℂ)
          = (r : ℂ) ^ ((-(1 / 2) - S) + (W - 1)) * (r : ℂ) ^ (1 : ℂ) := by
              rw [Complex.cpow_one]
        _ = (r : ℂ) ^ (((-(1 / 2) - S) + (W - 1)) + 1) :=
              (Complex.cpow_add _ _ hrne).symm
    rw [step2, hA]
  rw [h1, h2, h3]
  calc (r : ℂ) ^ (-(1 / 2) - S) * (x : ℂ) ^ (-(1 / 2) - S)
        * ((r : ℂ) ^ (W - 1) * (((1 + x : ℝ)) : ℂ) ^ (W - 1)) * (r : ℂ)
      = ((r : ℂ) ^ (-(1 / 2) - S) * (r : ℂ) ^ (W - 1) * (r : ℂ))
        * ((x : ℂ) ^ (-(1 / 2) - S) * (((1 + x : ℝ)) : ℂ) ^ (W - 1)) := by ring
    _ = (r : ℂ) ^ (W - 1 / 2 - S)
        * ((x : ℂ) ^ (-(1 / 2) - S) * (((1 + x : ℝ)) : ℂ) ^ (W - 1)) := by rw [hcomb]

open MeasureTheory in
/-- **Affine substitution on `(0,∞)`, complex-valued.**  For `r > 0`,

  ∫_0^∞ g u du = ∫_0^∞ r • g (r x) dx.

This is `integral_image_eq_integral_abs_deriv_smul`, which is stated for any normed space
over ℝ and therefore applies to complex-valued `g` — `integral_comp_mul_deriv_Ioi` does
not, since it is real-valued only. -/
theorem integral_Ioi_scale (r : ℝ) (hr : 0 < r) (g : ℝ → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), g u = ∫ x in Set.Ioi (0 : ℝ), r • g (r * x) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => r * x) r (Set.Ioi (0 : ℝ)) x := by
    intro x _
    simpa using ((hasDerivAt_id x).const_mul r).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => r * x) (Set.Ioi (0 : ℝ)) := by
    intro a _ b _ hab
    exact mul_left_cancel₀ (ne_of_gt hr) hab
  have him : (fun x : ℝ => r * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_Ioi.mpr (mul_pos hr hx)
    · intro hy
      refine ⟨y / r, Set.mem_Ioi.mpr (div_pos hy hr), ?_⟩
      field_simp
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    (f := fun x : ℝ => r * x) (f' := fun _ => r) measurableSet_Ioi hderiv hinj g
  rw [him, abs_of_pos hr] at h
  exact h

open MeasureTheory in
/-- **(7.7), step 1: the affine scaling.**  For `r > 0`,

  ∫_0^∞ u^(-1/2-S) (u+r)^(W-1) du = r^(W-1/2-S) ∫_0^∞ x^(-1/2-S) (1+x)^(W-1) dx.

The substitution `u = r x` (with Jacobian `r`) is `integral_Ioi_scale`, and the pointwise
bookkeeping is `integrand_scale`. -/
theorem beta_scale_Ioi (r : ℝ) (hr : 0 < r) (S W : ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-(1 / 2) - S) * (((u + r : ℝ)) : ℂ) ^ (W - 1)
      = (r : ℂ) ^ (W - 1 / 2 - S)
        * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2) - S) * (((1 + x : ℝ)) : ℂ) ^ (W - 1) :=
by
  rw [integral_Ioi_scale r hr
    (fun u : ℝ => (u : ℂ) ^ (-(1 / 2) - S) * (((u + r : ℝ)) : ℂ) ^ (W - 1))]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      r • (((r * x : ℝ) : ℂ) ^ (-(1 / 2) - S) * (((r * x + r : ℝ)) : ℂ) ^ (W - 1))
        = (r : ℂ) ^ (W - 1 / 2 - S)
          * ((x : ℂ) ^ (-(1 / 2) - S) * (((1 + x : ℝ)) : ℂ) ^ (W - 1)) := by
    intro x hx
    rw [Complex.real_smul, mul_comm]
    exact integrand_scale hr (le_of_lt (Set.mem_Ioi.mp hx)) S W
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]

open MeasureTheory in
/-- **The two cpows split at the pole-free quotient.** -/
theorem cpow_div_one_sub (A : ℂ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (((t / (1 - t) : ℝ)) : ℂ) ^ A = (t : ℂ) ^ A / (((1 - t : ℝ)) : ℂ) ^ A := by
  have ht0 : (0 : ℝ) ≤ t := ht.le
  have h1t0 : (0 : ℝ) ≤ 1 - t := by linarith
  rw [← Complex.div_cpow_ofReal_nonneg ht0 h1t0 A]
  push_cast
  rfl

open MeasureTheory in
theorem cpow_one_div_one_sub (B : ℂ) {t : ℝ} (ht1 : t < 1) :
    (((1 / (1 - t) : ℝ)) : ℂ) ^ B = 1 / (((1 - t : ℝ)) : ℂ) ^ B := by
  have h1t0 : (0 : ℝ) ≤ 1 - t := by linarith
  have h := Complex.div_cpow_ofReal_nonneg (zero_le_one : (0 : ℝ) ≤ 1) h1t0 B
  rw [show (((1 : ℝ)) : ℂ) = 1 from by norm_num, Complex.one_cpow] at h
  rw [show (((1 / (1 - t) : ℝ)) : ℂ) = ((1 : ℝ) : ℂ) / (((1 - t : ℝ)) : ℂ) by
    push_cast
    ring]
  exact h


open MeasureTheory in
/-- **Moebius substitution, pointwise.**  For `0 < t < 1`,

  (1/(1-t)^2) * ((t/(1-t))^A * (1/(1-t))^B) = t^A * (1-t)^(-(A+B+2)),

with every `1-t` written as `1 - (t : C)`.  The two quotient splits are the lemmas above;
the `r`-powers combine through `cpow_add`, and the negative exponent splits as
`-(A+B+2) = -(A+B) + (-2)` with `cpow_sub`. -/
theorem integrand_mobius (A B : ℂ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (((1 / (1 - t) ^ 2 : ℝ)) : ℂ)
        * ((((t / (1 - t) : ℝ)) : ℂ) ^ A * (((1 / (1 - t) : ℝ)) : ℂ) ^ B)
      = (t : ℂ) ^ A * (1 - (t : ℂ)) ^ (-(A + B + 2)) := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hne : (1 - (t : ℂ)) ≠ 0 := by
    have h : (((1 - t : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h1t
    simpa using h
  rw [cpow_div_one_sub A ht ht1, cpow_one_div_one_sub B ht1]
  push_cast
  have hsq : (1 - (t : ℂ)) ^ (2 : ℂ) = (1 - (t : ℂ)) ^ 2 := by
    norm_num [Complex.cpow_natCast]
  have hneg : (1 - (t : ℂ)) ^ (-(A + B + 2))
      = (1 / (1 - (t : ℂ)) ^ (A + B)) * (1 / (1 - (t : ℂ)) ^ (2 : ℂ)) := by
    rw [show -(A + B + 2) = (-(A + B)) + (-(2 : ℂ)) from by ring,
      Complex.cpow_add _ _ hne]
    congr 1
    · rw [show (-(A + B)) = 0 - (A + B) from by ring, Complex.cpow_sub 0 (A + B) hne]
      simp
    · rw [show (-(2 : ℂ)) = 0 - 2 from by ring, Complex.cpow_sub 0 2 hne]
      simp
  rw [hneg, hsq]
  have hcpow : (1 - (t : ℂ)) ^ A * (1 - (t : ℂ)) ^ B = (1 - (t : ℂ)) ^ (A + B) :=
    (Complex.cpow_add _ _ hne).symm
  rw [← hcpow]
  field_simp


open MeasureTheory in
/-- **(7.7), step 2: the Moebius substitution.**  For complex `A`, `B`,

  ∫_0^∞ x^A (1+x)^B dx = ∫_0^1 t^A (1-t)^(-(A+B+2)) dt.

The change of variables is the project's `integral_Ioi_eq_mobius` (in `Mobius2.lean`),
which already packages `integral_image_eq_integral_abs_deriv_smul` for the Moebius map
`t |-> h t/(1-t)`; the cpow bookkeeping is `integrand_mobius` together with
`1 + t/(1-t) = 1/(1-t)`. -/
theorem integral_Ioi_mobius (A B : ℂ) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ A * (((1 + x : ℝ)) : ℂ) ^ B
      = ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ A * (1 - (t : ℂ)) ^ (-(A + B + 2)) := by
  rw [integral_Ioi_eq_mobius one_pos]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
  have hone : (1 : ℝ) + t / (1 - t) = 1 / (1 - t) := by
    field_simp
    ring
  have ht' : (1 : ℝ) * t / (1 - t) = t / (1 - t) := by ring_nf
  rw [ht', hone]
  exact integrand_mobius A B ht.1 ht.2

open MeasureTheory in
/-- **(7.7), second identity.**  For complex `A` and `B`,

  ∫_0^∞ x^A (1+x)^B dx = B(A+1, -(A+B+1)),

which is the second line of (7.7) after reading off `A = -1/2-s`, `B = w-1`: then
`A+1 = 1/2-s` and `-(A+B+1) = 1/2+s-w`.  The bridge from the `(0,1)` set integral to
`Complex.betaIntegral` is `intervalIntegral.integral_of_le` followed by
`MeasureTheory.integral_Ioc_eq_integral_Ioo`. -/
theorem beta_halfline (A B : ℂ) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ A * (((1 + x : ℝ)) : ℂ) ^ B
      = Complex.betaIntegral (A + 1) (-(A + B + 1)) := by
  rw [integral_Ioi_mobius A B]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
  have h1 : (A + 1) - 1 = A := by ring
  have h2 : (-(A + B + 1)) - 1 = -(A + B + 2) := by ring
  rw [h1, h2]

open MeasureTheory in
/-- **(7.7), second identity, final form.**  For `r > 0` and complex `s`, `w`,

  ∫_0^∞ u^(-1/2-s) (u+r)^(w-1) du = r^(w-1/2-s) B(1/2-s, 1/2+s-w),

which is the second line of (7.7) verbatim.  It is `beta_scale_Ioi` (step 1) composed with
`beta_halfline` (step 2 + 3), with the two exponent identifications `A+1 = 1/2-S` and
`-(A+B+1) = 1/2+S-W`. -/
theorem beta_halfline_scaled (r : ℝ) (hr : 0 < r) (S W : ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-(1 / 2) - S) * (((u + r : ℝ)) : ℂ) ^ (W - 1)
      = (r : ℂ) ^ (W - 1 / 2 - S) * Complex.betaIntegral (1 / 2 - S) (1 / 2 + S - W) := by
  rw [beta_scale_Ioi r hr S W, beta_halfline (-(1 / 2) - S) (W - 1)]
  have h1 : (-(1 / 2) - S : ℂ) + 1 = 1 / 2 - S := by ring
  have h2 : -((-(1 / 2) - S) + (W - 1) + 1) = 1 / 2 + S - W := by ring
  rw [h1, h2]

open MeasureTheory in
/-- **The positive-difference convolution, complexified.**  Lemma 7.2 works with the
weight already complexified because the Mellin inversion makes it so. -/
noncomputable def C0c (Φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), Φ u * Φ (u + y)

/-- **The Mellin transform of the weight.** -/
noncomputable def tildePhi (Φ : ℝ → ℂ) (w : ℂ) : ℂ := mellin Φ w

open MeasureTheory in
/-- **The Mellin transform of `C0`.** -/
noncomputable def tildeC0 (Φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), C0c Φ y * (y : ℂ) ^ (w - 1)

open MeasureTheory in
/-- **The vertical contour integral** `(1/2πi) ∫_(σ) f ds`, the normalisation used
throughout section 7. -/
noncomputable def contour (σ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ t : ℝ, f ((σ : ℂ) + (t : ℂ) * Complex.I)


open MeasureTheory in
/-- **(7.8), Fubini step.**  The two integrations in the definition of `C0c` can be
swapped, i.e. `tildeC0` is the integral over the quadrant `(0,∞)^2`.  This is
`setIntegral_prod`, which is what the previous round's probe was looking for: it converts
an iterated set integral into an integral over the product set, and needs `IntegrableOn`
for the product measure rather than for `volume.prod volume`. -/
theorem tildeC0_eq_prod {Φ : ℝ → ℂ} (w : ℂ)
    (hint : IntegrableOn
      (Function.uncurry (fun (y u : ℝ) => Φ u * Φ (u + y) * (y : ℂ) ^ (w - 1)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    tildeC0 Φ w
      = ∫ z in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          Φ z.2 * Φ (z.2 + z.1) * (z.1 : ℂ) ^ (w - 1) := by
  have h1 : ∀ y : ℝ, C0c Φ y * (y : ℂ) ^ (w - 1)
      = ∫ u in Set.Ioi (0 : ℝ),
          (fun p : ℝ × ℝ => Φ p.2 * Φ (p.2 + p.1) * (p.1 : ℂ) ^ (w - 1)) (y, u) := by
    intro y
    unfold C0c
    rw [← MeasureTheory.integral_mul_const]
  unfold tildeC0
  simp_rw [h1]
  exact (setIntegral_prod _ hint).symm

open MeasureTheory in
/-- **Half-line translation.**  For any `u`,

  ∫_{r > u} g (r - u) dr = ∫_{y > 0} g y dy,

the change of variables `y = r - u` restricted to the half line.  Mathlib has the
full-line version (`integral_sub_right_eq_self`) but not the half-line one, so this goes
through `integral_image_eq_integral_abs_deriv_smul` with `f r = r - u`, whose image of
`Ioi u` is `Ioi 0` and whose derivative is `1`. -/
theorem integral_Ioi_sub_shift (g : ℝ → ℂ) (u : ℝ) :
    ∫ r in Set.Ioi u, g (r - u) = ∫ y in Set.Ioi (0 : ℝ), g y := by
  have hderiv : ∀ r ∈ Set.Ioi u,
      HasDerivWithinAt (fun r : ℝ => r - u) 1 (Set.Ioi u) r := by
    intro r _
    simpa using ((hasDerivAt_id r).sub_const u).hasDerivWithinAt
  have hinj : Set.InjOn (fun r : ℝ => r - u) (Set.Ioi u) := by
    intro a _ b _ hab
    simpa using hab
  have him : (fun r : ℝ => r - u) '' Set.Ioi u = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hr])
    · intro hy
      exact ⟨y + u, Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy]), by ring⟩
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi u)
    (f := fun r : ℝ => r - u) (f' := fun _ => 1) measurableSet_Ioi hderiv hinj g
  rw [him] at h
  simpa using h.symm

open MeasureTheory in
/-- **(7.8), the substitution `r = u + y`.**  Keeping the outer integration in `y` --
which is where `tildeC0` naturally lives -- the substitution is a half-line translation
for each fixed `y`, so no planar shear is needed:

  tildeC0 Φ w = ∫_{y>0} (∫_{r>y} Φ (r-y) Φ r dr) y^(w-1) dy.

That is `integral_Ioi_sub_shift` with `g t = Φ t * Φ (t+y)`, applied inside the inner
integral. -/
theorem tildeC0_iter (Φ : ℝ → ℂ) (w : ℂ) :
    tildeC0 Φ w
      = ∫ y in Set.Ioi (0 : ℝ), (∫ r in Set.Ioi y, Φ (r - y) * Φ r) * (y : ℂ) ^ (w - 1) :=
by
  unfold tildeC0 C0c
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  congr 1
  rw [← integral_Ioi_sub_shift (fun t : ℝ => Φ t * Φ (t + y)) y]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  have h : (r - y) + y = r := by ring
  rw [h]

open MeasureTheory in
/-- **The translated half-line Beta integral.**  For `u > 0`,

  ∫_0^∞ x^A (x+u)^B dx = u^(A+B+1) B(A+1, -(A+B+1)).

The substitution is `x |-> u x` (`integral_Ioi_scale`); the pointwise bookkeeping
`u * (u x)^A (u x + u)^B = u^(A+B+1) x^A (1+x)^B` is only needed on `x > 0`, which is
where the cpow factorisations hold (`(u x)^A = u^A x^A` needs `x >= 0`). -/
theorem beta_halfline_shift (A B : ℂ) {u : ℝ} (hu : 0 < u) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ A * (((x + u : ℝ)) : ℂ) ^ B
      = (u : ℂ) ^ (A + B + 1) * Complex.betaIntegral (A + 1) (-(A + B + 1)) := by
  have hun : (0 : ℝ) ≤ u := hu.le
  have hune : (u : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hu
  rw [integral_Ioi_scale u hu (fun t : ℝ => (t : ℂ) ^ A * (((t + u : ℝ)) : ℂ) ^ B)]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      u • (((u * x : ℝ) : ℂ) ^ A * (((u * x + u : ℝ)) : ℂ) ^ B)
        = (u : ℂ) ^ (A + B + 1) * ((x : ℂ) ^ A * (((1 + x : ℝ)) : ℂ) ^ B) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := (Set.mem_Ioi.mp hx).le
    have h1 : (((u * x : ℝ)) : ℂ) ^ A = (u : ℂ) ^ A * (x : ℂ) ^ A := by
      rw [← Complex.mul_cpow_ofReal_nonneg hun hx0 A]
      push_cast
      rfl
    have hx1 : (0 : ℝ) ≤ 1 + x := by linarith
    have h2 : (((u * x + u : ℝ)) : ℂ) = (u : ℂ) * (((1 + x : ℝ)) : ℂ) := by
      push_cast
      ring
    have h3 : ((u : ℂ) * (((1 + x : ℝ)) : ℂ)) ^ B
        = (u : ℂ) ^ B * (((1 + x : ℝ)) : ℂ) ^ B :=
      Complex.mul_cpow_ofReal_nonneg hun hx1 B
    rw [h1, h2, h3, Complex.real_smul]
    have hA : A + B + 1 = A + (B + 1) := by ring
    rw [hA, Complex.cpow_add _ _ hune, Complex.cpow_add _ _ hune, Complex.cpow_one]
    ring
  rw [show (∫ x in Set.Ioi (0 : ℝ),
        u • (((u * x : ℝ) : ℂ) ^ A * (((u * x + u : ℝ)) : ℂ) ^ B))
      = ∫ x in Set.Ioi (0 : ℝ), (u : ℂ) ^ (A + B + 1)
          * ((x : ℂ) ^ A * (((1 + x : ℝ)) : ℂ) ^ B) from
    setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [MeasureTheory.integral_const_mul, beta_halfline A B]

open MeasureTheory in
/-- **The contour integral matches Mathlib's `mellinInv`.**  The paper writes
`(1/2πi) ∫_(σ) f(s) ds`; along the vertical line `s = σ + i t` we have `ds = i dt`, so that
is `(1/2π) ∫ f(σ + i t) dt` -- exactly `mellinInv`'s normalisation.  In particular
`contour σ (fun s => x^(-s) * f s) = mellinInv σ f x`. -/
theorem contour_eq_mellinInv (σ : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    contour σ (fun s => (x : ℂ) ^ (-s) * f s) = mellinInv σ f x := by
  simp only [contour, mellinInv, smul_eq_mul]
  rw [Complex.real_smul]
  congr 1
  push_cast
  ring

open MeasureTheory in
/-- **Mellin inversion in the paper's notation.**  For `x > 0`, if `f` is Mellin
convergent at `σ`, `mellin f` is vertical-integrable at `σ`, and `f` is continuous at `x`,
then `f x = (1/2πi) ∫_(σ) x^(-s) (mellin f) s ds`. -/
theorem contour_mellin_inv {f : ℝ → ℂ} {σ : ℝ} {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f σ) (hFf : Complex.VerticalIntegrable (mellin f) σ)
    (hfx : ContinuousAt f x) :
    contour σ (fun s => (x : ℂ) ^ (-s) * mellin f s) = f x := by
  rw [contour_eq_mellinInv]
  exact mellinInv_mellin_eq σ f hx hf hFf hfx

open MeasureTheory in
/-- **Fubini on the quadrant.**  Swapping the two integrations when both are restricted to
`(0,∞)` -- the half-line analogue of `integral_integral_swap`, and the point that blocked
round 14.  The input is `IntegrableOn` for the product set, which is what
`setIntegral_prod` asks for; `Measure.prod_restrict` converts it into the integrability
needed for the restricted product measure. -/
theorem integral_Ioi_Ioi_swap (f : ℝ → ℝ → ℂ)
    (hint : IntegrableOn (Function.uncurry (fun (y r : ℝ) => f y r))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    ∫ y in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ), f y r
      = ∫ r in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), f y r := by
  have h2 : Integrable (Function.uncurry (fun (y r : ℝ) => f y r))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hint
  exact MeasureTheory.integral_integral_swap h2

open MeasureTheory in
/-- **Turning a truncated integral into an indicator integral.**  For `y ≥ 0`,

  ∫_{r > 0} [y < r] g r = ∫_{r > y} g r.

Both sides integrate `g` over `(y, ∞)`; the left one sits inside `(0, ∞)` with the
indicator `r > y`, and `(0,∞) ∩ (y,∞) = (y,∞)` because `y ≥ 0`. -/
theorem setIntegral_Ioi_ite (g : ℝ → ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ∫ r in Set.Ioi (0 : ℝ), (if y < r then g r else 0)
      = ∫ r in Set.Ioi y, g r := by
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioi y = Set.Ioi y := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨lt_of_le_of_lt hy h, h⟩
  have h1 : (fun r => if y < r then g r else 0) = (Set.Ioi y).indicator g := by
    funext r
    rw [Set.indicator_apply]
    by_cases h : y < r
    · simp [h, Set.mem_Ioi]
    · simp [h, Set.mem_Ioi]
  rw [← hset, h1, MeasureTheory.setIntegral_indicator (measurableSet_Ioi (a := y))]

open MeasureTheory in
/-- **(7.8), step A: the triangular swap.**  For an integrand vanishing off the triangle
`0 < y < r` (which is the case after the indicator is absorbed),

  ∫_{y>0} ∫_{r>y} f = ∫_{r>0} ∫_{y>0} [y<r] f,

i.e. the two iterated integrals over the triangle agree.  `setIntegral_Ioi_ite` turns the
inner truncated integral into the indicator form on `(0,∞)`, and then `integral_Ioi_Ioi_swap`
does the Fubini step.  This is the obstruction that the (7.10) work avoided by staying on the
full line; here it cannot be avoided, because `y^(w-1)` does not vanish off `y > 0`. -/
theorem integral_Ioi_triangle (f : ℝ → ℝ → ℂ)
    (hint : IntegrableOn (Function.uncurry (fun (y r : ℝ) => if y < r then f y r else 0))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    ∫ y in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi y, f y r
      = ∫ r in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
          (if y < r then f y r else 0) := by
  have h1 : ∀ y ∈ Set.Ioi (0 : ℝ),
      (∫ r in Set.Ioi y, f y r)
        = ∫ r in Set.Ioi (0 : ℝ), (if y < r then f y r else 0) := by
    intro y hy
    exact (setIntegral_Ioi_ite (fun r => f y r) (le_of_lt (Set.mem_Ioi.mp hy))).symm
  rw [show (∫ y in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi y, f y r)
      = ∫ y in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ),
          (if y < r then f y r else 0) from
    setIntegral_congr_fun measurableSet_Ioi h1]
  rw [integral_Ioi_Ioi_swap (fun y r => if y < r then f y r else 0) hint]

open MeasureTheory in
/-- **(7.8), step C: the inner Beta integral on a segment.**  For `r > 0`,

  ∫_{0<y<r} y^A (r-y)^B dy = r^(A+B+1) B(A+1, B+1).

The substitution is `y = r z`, which carries `(0,1)` onto `(0,r)`; the pointwise
bookkeeping is `(r z)^A (r - r z)^B = r^(A+B+1) z^A (1-z)^B`, and the remaining `(0,1)`
integral is `Complex.betaIntegral` by definition. -/
theorem integral_Ioo_beta (A B : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ y in Set.Ioo (0 : ℝ) r, (y : ℂ) ^ A * (((r - y : ℝ)) : ℂ) ^ B
      = (r : ℂ) ^ (A + B + 1) * Complex.betaIntegral (A + 1) (B + 1) := by
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun z : ℝ => r * z) r (Set.Ioo (0 : ℝ) 1) z := by
    intro z _
    simpa using ((hasDerivAt_id z).const_mul r).hasDerivWithinAt
  have hinj : Set.InjOn (fun z : ℝ => r * z) (Set.Ioo (0 : ℝ) 1) := by
    intro a _ b _ hab
    have h : r * a = r * b := hab
    exact mul_left_cancel₀ (ne_of_gt hr) h
  have him : (fun z : ℝ => r * z) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mul_pos hr hz.1, mul_lt_of_lt_one_right hr hz.2⟩
    · intro hy
      refine ⟨y / r, ⟨div_pos hy.1 hr, (div_lt_one hr).mpr hy.2⟩, ?_⟩
      field_simp
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
    (f := fun z : ℝ => r * z) (f' := fun _ => r) measurableSet_Ioo hderiv hinj
    (fun y : ℝ => (y : ℂ) ^ A * (((r - y : ℝ)) : ℂ) ^ B)
  rw [him] at h
  rw [h]
  have hpt : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      |r| • (((r * z : ℝ) : ℂ) ^ A * (((r - r * z : ℝ)) : ℂ) ^ B)
        = (r : ℂ) ^ (A + B + 1) * ((z : ℂ) ^ A * (((1 - z : ℝ)) : ℂ) ^ B) := by
    intro z hz
    have hz0 : (0 : ℝ) ≤ z := hz.1.le
    have hz1 : (0 : ℝ) ≤ 1 - z := by linarith [hz.2]
    have hr0 : (0 : ℝ) ≤ r := hr.le
    have h1 : (((r * z : ℝ)) : ℂ) ^ A = (r : ℂ) ^ A * (z : ℂ) ^ A := by
      rw [← Complex.mul_cpow_ofReal_nonneg hr0 hz0 A]
      push_cast
      rfl
    have h2 : ((r - r * z : ℝ) : ℂ) = (r : ℂ) * (((1 - z : ℝ)) : ℂ) := by
      push_cast
      ring
    have h3 : ((r : ℂ) * (((1 - z : ℝ)) : ℂ)) ^ B
        = (r : ℂ) ^ B * (((1 - z : ℝ)) : ℂ) ^ B :=
      Complex.mul_cpow_ofReal_nonneg hr0 hz1 B
    rw [h1, h2, h3, abs_of_pos hr, Complex.real_smul]
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
    have hA : A + B + 1 = A + (B + 1) := by ring
    rw [hA, Complex.cpow_add _ _ hrne, Complex.cpow_add _ _ hrne, Complex.cpow_one]
    ring
  rw [show (∫ z in Set.Ioo (0 : ℝ) 1,
        |r| • (((r * z : ℝ) : ℂ) ^ A * (((r - r * z : ℝ)) : ℂ) ^ B))
      = ∫ z in Set.Ioo (0 : ℝ) 1, (r : ℂ) ^ (A + B + 1)
          * ((z : ℂ) ^ A * (((1 - z : ℝ)) : ℂ) ^ B) from
    setIntegral_congr_fun measurableSet_Ioo hpt]
  rw [MeasureTheory.integral_const_mul]
  rw [show (∫ a in Set.Ioo (0 : ℝ) 1, (a : ℂ) ^ A * (((1 - a : ℝ)) : ℂ) ^ B)
      = Complex.betaIntegral (A + 1) (B + 1) from by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun a _ => ?_)
    have e1 : (A + 1) - 1 = A := by ring
    have e2 : (B + 1) - 1 = B := by ring
    rw [e1, e2]
    push_cast
    ring]

open MeasureTheory in
/-- **Vanishing of the weight outside its support window.** -/
theorem eq_zero_of_not_mem_window {Φ : ℝ → ℂ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    {x : ℝ} (hx : x ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3)) : Φ x = 0 := by
  by_contra h
  exact hx (hsupp x h)

open MeasureTheory in
/-- **The support window is compact and away from `0`.** -/
theorem tsupport_subset_window {Φ : ℝ → ℂ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    tsupport Φ ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  have h1 : Function.support Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    fun x hx => hsupp x hx
  have h2 : closure (Function.support Φ) ⊆ closure (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
    closure_mono h1
  rw [closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)] at h2
  exact h2

open MeasureTheory in
/-- **`x^s` is differentiable on the support window.** -/
theorem hasDerivAt_cpow_of_mem_tsupport {Φ : ℝ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    {x : ℝ} (hx : x ∈ tsupport Φ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
  have hmem := tsupport_subset_window hsupp hx
  have hxpos : (0 : ℝ) < x := by linarith [hmem.1]
  exact hasDerivAt_ofReal_cpow_const (ne_of_gt hxpos) hs


open MeasureTheory in
/-- **The weight vanishes at the two endpoints of its window.**  This is what makes the
interval integration by parts of the Mellin identity boundary-free: `Φ` is continuous and
`Φ = 0` off `(1/3, 2/3)`, so `Φ (1/3) = Φ (2/3) = 0`.

This is why the interval route is better than the line route: the whole computation then
happens on `[1/3, 2/3]`, where `x |-> (x : C)^s` is honestly continuous, sidestepping the
principal-branch obstruction recorded in round 28. -/
theorem window_endpoint_eq_zero {Φ : ℝ → ℂ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Φ (1 / 3) = 0 ∧ Φ (2 / 3) = 0 := by
  have hleft : Φ (1 / 3) = 0 := by
    by_contra h
    have := hsupp _ h
    exact absurd this.1 (by norm_num)
  have hright : Φ (2 / 3) = 0 := by
    by_contra h
    have := hsupp _ h
    exact absurd this.2 (by norm_num)
  exact ⟨hleft, hright⟩
end BandCollapse