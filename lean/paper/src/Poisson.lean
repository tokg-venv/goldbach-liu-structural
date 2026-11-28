import Mathlib

/-!
# The Poisson kernel integral (Proposition 4.2, the case `L = 0`)

The paper's kernel is

    A_sigma(L) = int_ℝ exp (i t L) / ((1+sigma)^2 + t^2) dt,

and Proposition 4.2 states that as the truncation `T -> infinity`,

    A_sigma(L) -> (pi / (1+sigma)) * exp (-(1+sigma) |L|),

so that the integrand of the Hilbert--Schmidt functional is exponentially
small unless `|log (n/m)| <~ 1`.  This file proves the value at `L = 0`,
which is the normalising constant of that statement and the quantity that
appears in the paper's `B_m`.
-/

namespace BandCollapse

/-- **The Poisson kernel integral at `L = 0`.**  For `1 + sigma > 0`,
`int dt / ((1+sigma)^2 + t^2) = pi / (1+sigma)`.  This is `A_sigma(0)`. -/
theorem integral_poisson_zero {sigma : ℝ} (h : 0 < 1 + sigma) :
    ∫ t : ℝ, ((1 + sigma) ^ 2 + t ^ 2)⁻¹ = Real.pi / (1 + sigma) := by
  have hne : (1 + sigma) ≠ 0 := ne_of_gt h
  have hkey : ∀ t : ℝ,
      ((1 + sigma) ^ 2 + t ^ 2)⁻¹
        = (1 + sigma)⁻¹ ^ 2 * (1 + ((1 + sigma)⁻¹ * t) ^ 2)⁻¹ := by
    intro t
    field_simp
  calc ∫ t : ℝ, ((1 + sigma) ^ 2 + t ^ 2)⁻¹
      = ∫ t : ℝ, (1 + sigma)⁻¹ ^ 2 * (1 + ((1 + sigma)⁻¹ * t) ^ 2)⁻¹ := by
        simp only [hkey]
    _ = (1 + sigma)⁻¹ ^ 2 * ∫ t : ℝ, (1 + ((1 + sigma)⁻¹ * t) ^ 2)⁻¹ := by
        rw [MeasureTheory.integral_const_mul]
    _ = (1 + sigma)⁻¹ ^ 2 * (Real.pi / |(1 + sigma)⁻¹|) := by
        rw [integral_univ_inv_one_add_mul_sq]
    _ = Real.pi / (1 + sigma) := by
        rw [abs_of_pos (inv_pos.mpr h)]
        field_simp

/-- The same constant in the form used by the paper's `B_m`:
`int dt / ((1+sigma)^2 + t^2) = pi * (1+sigma)^-1`. -/
theorem integral_poisson_zero' {sigma : ℝ} (h : 0 < 1 + sigma) :
    ∫ t : ℝ, ((1 + sigma) ^ 2 + t ^ 2)⁻¹ = Real.pi * (1 + sigma)⁻¹ := by
  rw [integral_poisson_zero h, div_eq_mul_inv]

/-- The paper's normalisation.  The definition of `B_m` in Theorem 3.4 is
`sum_sigma m^(-2-2 sigma) / (2 (1+sigma))`, and the factor `1/(2(1+sigma))`
is exactly the Poisson integral `A_sigma(0)` divided by `2 pi`. -/
theorem one_div_two_mul_eq_poisson {sigma : ℝ} (h : 0 < 1 + sigma) :
    (2 * (1 + sigma))⁻¹
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, ((1 + sigma) ^ 2 + t ^ 2)⁻¹ := by
  rw [integral_poisson_zero h]
  field_simp

/-! ## The one-sided exponential, the source of the exponential kernel

The paper's kernel `1/(1 + sigma + it)` is the Laplace transform of a
one-sided exponential, which is why `H(n)` reduces to an exponential kernel
on a half-line (eq. Hkernel of the paper).  The real part of that
representation is elementary: -/

/-- **The Laplace integral.**  `int_0^inf exp (-a u) du = 1/a` for `a > 0`.
This is the real part of the identity `1/(a + i omega) = int_0^inf
exp (-(a + i omega) u) du`, which is where the one-sided exponential kernel
comes from. -/
theorem integral_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ in Set.Ioi 0, Real.exp (-a * u) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith : -a < 0) 0
  simpa [mul_neg, Real.exp_zero] using h

/-- The same identity in the form used by the paper: the decay rate of the
one-sided exponential is the real part of the kernel's pole. -/
theorem integral_exp_neg_Ioi' {sigma : ℝ} (h : 0 < 1 + sigma) :
    ∫ u : ℝ in Set.Ioi 0, Real.exp (-(1 + sigma) * u) = (1 + sigma)⁻¹ := by
  exact integral_exp_neg_Ioi h

end BandCollapse
