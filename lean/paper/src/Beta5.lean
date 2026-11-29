import Beta4
import Mathlib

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
end BandCollapse