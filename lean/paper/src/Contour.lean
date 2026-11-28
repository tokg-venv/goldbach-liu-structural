import Poisson

/-!
# The contour kernel (the analytic layer, first object)

The functional `H(n)` of the paper is the `L^2` pairing of the test function
with the kernel `n^{-s}/(1+s)` taken on the two vertical lines of the
contour.  The analytic content of that definition is that the kernel is
square-integrable, with an explicit norm.  This file proves exactly that:

    int_R || 1 / (1 + sigma + i t) ||^2 dt = pi / (1 + sigma),

which is the Poisson integral of `Poisson.lean` read as an `L^2` norm.  With
this the functional is bounded, and the bound is the constant `B` that
appears in the paper's estimates.
-/

open MeasureTheory

namespace BandCollapse

/-- The kernel of the functional on the line `Re s = sigma`, without the
`n^{-sigma}` normalisation (which is a real scalar). -/
noncomputable def lineKernel (sigma : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (((1 + sigma : ℂ) + t * Complex.I))⁻¹ * Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)

/-- The squared modulus of the bare kernel `1/(1 + sigma + i t)`. -/
theorem norm_sq_inv_line {sigma t : ℝ} :
    ‖(((1 + sigma : ℂ) + t * Complex.I))⁻¹‖ ^ 2
      = ((1 + sigma) ^ 2 + t ^ 2)⁻¹ := by
  by_cases hnz : ((1 + sigma : ℂ) + t * Complex.I) = 0
  · have hre : 1 + sigma = 0 := by
      have h := congrArg Complex.re hnz
      simpa using h
    have him : t = 0 := by
      have h := congrArg Complex.im hnz
      simpa using h
    rw [hnz]
    have hz : (1 + sigma) ^ 2 + t ^ 2 = 0 := by
      rw [hre, him]
      ring
    simp [hz]
  · have hsq : ‖((1 + sigma : ℂ) + t * Complex.I)‖ ^ 2
        = (1 + sigma) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      ring
    rw [norm_inv, inv_pow, hsq]

/-- The modulus of the exponential factor is `1`, so the whole kernel has the
same modulus as the bare one. -/
theorem norm_lineKernel {sigma : ℝ} (n : ℕ) (t : ℝ) :
    ‖lineKernel sigma n t‖
      = ‖(((1 + sigma : ℂ) + t * Complex.I))⁻¹‖ := by
  unfold lineKernel
  rw [norm_mul, Complex.norm_exp]
  have hre : (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I).re = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre, Real.exp_zero, mul_one]

/-- **The `L^2` norm of the kernel.**  `int || 1/(1+sigma+it) ||^2 dt =
pi/(1+sigma)`, which is the Poisson integral of `Poisson.lean`. -/
theorem integral_norm_sq_line {sigma : ℝ} (h : 0 < 1 + sigma) :
    ∫ t : ℝ, ‖(((1 + sigma : ℂ) + t * Complex.I))⁻¹‖ ^ 2
      = Real.pi / (1 + sigma) := by
  have hfun : ∀ t : ℝ, ‖(((1 + sigma : ℂ) + t * Complex.I))⁻¹‖ ^ 2
      = ((1 + sigma) ^ 2 + t ^ 2)⁻¹ :=
    fun t => norm_sq_inv_line
  simp only [hfun]
  exact integral_poisson_zero h

/-- The same for the full kernel with its oscillating factor. -/
theorem integral_norm_sq_lineKernel {sigma : ℝ} (h : 0 < 1 + sigma) (n : ℕ) :
    ∫ t : ℝ, ‖lineKernel sigma n t‖ ^ 2 = Real.pi / (1 + sigma) := by
  have hfun : ∀ t : ℝ, ‖lineKernel sigma n t‖ ^ 2
      = ‖(((1 + sigma : ℂ) + t * Complex.I))⁻¹‖ ^ 2 :=
    fun t => by rw [norm_lineKernel]
  simp only [hfun]
  exact integral_norm_sq_line h

/-- **Square-integrability of the bare kernel's modulus.**  The function
`t |-> ((1+sigma)^2 + t^2)^-1` is integrable; this is the hypothesis behind
the `L^2` membership of the contour kernel. -/
theorem integrable_inv_sq_add {sigma : ℝ} (h : 0 < 1 + sigma) :
    Integrable (fun t : ℝ => ((1 + sigma) ^ 2 + t ^ 2)⁻¹) := by
  have hne : (1 + sigma) ≠ 0 := ne_of_gt h
  have hkey : (fun t : ℝ => ((1 + sigma) ^ 2 + t ^ 2)⁻¹)
      = fun t : ℝ => (1 + sigma)⁻¹ ^ 2 * (1 + ((1 + sigma)⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    field_simp
  rw [hkey]
  exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hne)).const_mul _

/-- **The contour kernel is square-integrable.**  This is what makes the
functional `H(n)` a bounded linear functional on the contour's `L^2`. -/
theorem integrable_norm_sq_lineKernel {sigma : ℝ} (h : 0 < 1 + sigma) (n : ℕ) :
    Integrable (fun t : ℝ => ‖lineKernel sigma n t‖ ^ 2) := by
  have hfun : ∀ t : ℝ, ‖lineKernel sigma n t‖ ^ 2 = ((1 + sigma) ^ 2 + t ^ 2)⁻¹ := by
    intro t
    rw [norm_lineKernel, norm_sq_inv_line]
  simp only [hfun]
  exact integrable_inv_sq_add h

/-! ## The functional `H(n)` as an `L^2` pairing

`H(n)` is the pairing of the contour element with the kernel `n^{-s}/(1+s)`.
Having proved the kernel square-integrable, the pairing is an `L^2` inner
product, and Cauchy--Schwarz bounds it by the kernel's norm. -/

/-- Measurability of the kernel on one line (it is continuous away from the
single point where the denominator vanishes, hence a.e. strongly measurable). -/
theorem aestronglyMeasurable_lineKernel (sigma : ℝ) (n : ℕ) :
    AEStronglyMeasurable (lineKernel sigma n) (volume : Measure ℝ) := by
  unfold lineKernel
  fun_prop

/-- **The kernel is an `L^2` element.** -/
theorem memLp_lineKernel {sigma : ℝ} (h : 0 < 1 + sigma) (n : ℕ) :
    MemLp (lineKernel sigma n) 2 (volume : Measure ℝ) := by
  exact (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_lineKernel sigma n)).mpr
    (integrable_norm_sq_lineKernel h n)

/-- **The functional `H(n)`**, restricted to one line: the `L^2` pairing with
the kernel, weighted by the real scalar `n^{-sigma}`. -/
noncomputable def Hline {sigma : ℝ} (h : 0 < 1 + sigma) (n : ℕ)
    (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : ℂ :=
  (Real.rpow (n : ℝ) (-sigma) : ℂ) * inner (𝕜 := ℂ) u
    ((memLp_lineKernel h n).toLp (lineKernel sigma n))

/-- **The functional is bounded**, with the Cauchy--Schwarz constant. -/
theorem norm_Hline_le {sigma : ℝ} (h : 0 < 1 + sigma) (n : ℕ)
    (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ‖Hline h n u‖
      ≤ Real.rpow (n : ℝ) (-sigma) *
          ‖(memLp_lineKernel h n).toLp (lineKernel sigma n)‖ * ‖u‖ := by
  unfold Hline
  have hnn : (0 : ℝ) ≤ Real.rpow (n : ℝ) (-sigma) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u
    ((memLp_lineKernel h n).toLp (lineKernel sigma n))
  have h1 : Real.rpow (n : ℝ) (-sigma) * ‖inner (𝕜 := ℂ) u
      ((memLp_lineKernel h n).toLp (lineKernel sigma n))‖
      ≤ Real.rpow (n : ℝ) (-sigma) *
        (‖u‖ * ‖(memLp_lineKernel h n).toLp (lineKernel sigma n)‖) :=
    mul_le_mul_of_nonneg_left hcs hnn
  calc Real.rpow (n : ℝ) (-sigma) * ‖inner (𝕜 := ℂ) u
        ((memLp_lineKernel h n).toLp (lineKernel sigma n))‖
      ≤ Real.rpow (n : ℝ) (-sigma) *
        (‖u‖ * ‖(memLp_lineKernel h n).toLp (lineKernel sigma n)‖) := h1
    _ = Real.rpow (n : ℝ) (-sigma) *
          ‖(memLp_lineKernel h n).toLp (lineKernel sigma n)‖ * ‖u‖ := by ring

/-! ## The contour space and the two-line functional

The contour `Gamma_N` is two vertical lines, so the contour Hilbert space is
the product of two copies of `L^2(R)`.  The functional `H(n)` sums the two
line functionals with their `n^{-sigma}` weights. -/

/-- The contour Hilbert space: one `L^2` function per vertical line. -/
abbrev ContourSpace :=
  MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) × MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)

/-- **The functional `H(n)` on the full contour.** -/
noncomputable def Hcontour {alpha beta : ℝ} (ha : 0 < 1 + alpha) (hb : 0 < 1 + beta)
    (n : ℕ) (u : ContourSpace) : ℂ :=
  Hline ha n u.1 + Hline hb n u.2

/-- **Boundedness on the contour.**  The bound is the sum of the two line
bounds. -/
theorem norm_Hcontour_le {alpha beta : ℝ} (ha : 0 < 1 + alpha) (hb : 0 < 1 + beta)
    (n : ℕ) (u : ContourSpace) :
    ‖Hcontour ha hb n u‖
      ≤ Real.rpow (n : ℝ) (-alpha) *
            ‖(memLp_lineKernel ha n).toLp (lineKernel alpha n)‖ * ‖u.1‖
        + Real.rpow (n : ℝ) (-beta) *
            ‖(memLp_lineKernel hb n).toLp (lineKernel beta n)‖ * ‖u.2‖ := by
  unfold Hcontour
  calc ‖Hline ha n u.1 + Hline hb n u.2‖
      ≤ ‖Hline ha n u.1‖ + ‖Hline hb n u.2‖ := norm_add_le _ _
    _ ≤ Real.rpow (n : ℝ) (-alpha) *
            ‖(memLp_lineKernel ha n).toLp (lineKernel alpha n)‖ * ‖u.1‖
        + Real.rpow (n : ℝ) (-beta) *
            ‖(memLp_lineKernel hb n).toLp (lineKernel beta n)‖ * ‖u.2‖ :=
        add_le_add (norm_Hline_le ha n u.1) (norm_Hline_le hb n u.2)

end BandCollapse
