import MellinModelC

namespace BandCollapse

open MeasureTheory

/-!
# The model functions of Lemma 7.2: support on the line

`C0C`, `J0C` and `H0C = 2 C0C - J0C` are defined from `φ : ℝ → ℂ` supported in
`(1/3, 2/3)` (the model function `φ(u) = u^(-1/2) Φ(u)`).  This file records the resulting
support of the three functions, which is the input to (7.9): `H0C` is supported in
`[-1/3, 4/3]`, so in the logarithmic variable `x = log y` it is compactly supported to the
right and exponentially decaying to the left.
-/

variable {φ : ℝ → ℂ}

/-- If `φ` is supported in `(1/3, 2/3)`, then `C0C φ` vanishes for `y > 1/3`. -/
theorem C0C_eq_zero_of_one_third_lt
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {y : ℝ} (hy : 1 / 3 < y) :
    C0C φ y = 0 := by
  have hzero : ∀ u : ℝ, φ u * φ (u + y) = 0 := by
    intro u
    by_cases hu : φ u = 0
    · simp [hu]
    by_cases huy : φ (u + y) = 0
    · simp [huy]
    exfalso
    have h1 := hφ u hu
    have h2 := hφ (u + y) huy
    linarith [h1.1, h1.2, h2.1, h2.2]
  unfold C0C
  have hfun : (fun u : ℝ => φ u * φ (u + y)) = fun _ => (0 : ℂ) := funext hzero
  rw [hfun]
  simp

/-- If `φ` is supported in `(1/3, 2/3)`, then `C0C φ` vanishes for `y < -1/3`. -/
theorem C0C_eq_zero_of_lt_neg_one_third
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {y : ℝ} (hy : y < -(1 / 3)) :
    C0C φ y = 0 := by
  have hzero : ∀ u : ℝ, φ u * φ (u + y) = 0 := by
    intro u
    by_cases hu : φ u = 0
    · simp [hu]
    by_cases huy : φ (u + y) = 0
    · simp [huy]
    exfalso
    have h1 := hφ u hu
    have h2 := hφ (u + y) huy
    linarith [h1.1, h1.2, h2.1, h2.2]
  unfold C0C
  have hfun : (fun u : ℝ => φ u * φ (u + y)) = fun _ => (0 : ℂ) := funext hzero
  rw [hfun]
  simp

/-- If `φ` is supported in `(1/3, 2/3)`, then `J0C φ` vanishes for `y ≤ 2/3`. -/
theorem J0C_eq_zero_of_le_two_thirds
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {y : ℝ} (hy : y ≤ 2 / 3) :
    J0C φ y = 0 := by
  have hzero : ∀ u : ℝ, φ u * φ (y - u) = 0 := by
    intro u
    by_cases hu : φ u = 0
    · simp [hu]
    by_cases huy : φ (y - u) = 0
    · simp [huy]
    exfalso
    have h1 := hφ u hu
    have h2 := hφ (y - u) huy
    linarith [h1.1, h1.2, h2.1, h2.2]
  unfold J0C
  have hfun : (fun u : ℝ => φ u * φ (y - u)) = fun _ => (0 : ℂ) := funext hzero
  rw [hfun]
  simp

/-- If `φ` is supported in `(1/3, 2/3)`, then `J0C φ` vanishes for `4/3 < y`. -/
theorem J0C_eq_zero_of_four_thirds_lt
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {y : ℝ} (hy : 4 / 3 < y) :
    J0C φ y = 0 := by
  have hzero : ∀ u : ℝ, φ u * φ (y - u) = 0 := by
    intro u
    by_cases hu : φ u = 0
    · simp [hu]
    by_cases huy : φ (y - u) = 0
    · simp [huy]
    exfalso
    have h1 := hφ u hu
    have h2 := hφ (y - u) huy
    linarith [h1.1, h1.2, h2.1, h2.2]
  unfold J0C
  have hfun : (fun u : ℝ => φ u * φ (y - u)) = fun _ => (0 : ℂ) := funext hzero
  rw [hfun]
  simp

/-- `H0C = 2 C0C - J0C` vanishes for `y < -1/3`. -/
theorem H0C_eq_zero_of_lt
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {y : ℝ} (hy : y < -(1 / 3)) :
    H0C φ y = 0 := by
  unfold H0C
  rw [C0C_eq_zero_of_lt_neg_one_third hφ hy, J0C_eq_zero_of_le_two_thirds hφ (by linarith)]
  ring

/-- `H0C = 2 C0C - J0C` vanishes for `4/3 < y`. -/
theorem H0C_eq_zero_of_gt
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {y : ℝ} (hy : 4 / 3 < y) :
    H0C φ y = 0 := by
  unfold H0C
  rw [C0C_eq_zero_of_one_third_lt hφ (by linarith), J0C_eq_zero_of_four_thirds_lt hφ hy]
  ring

/-- `C0C` as an integral over the whole line (no restriction to `u > 0` is needed). -/
theorem C0C_eq_integral
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    C0C φ y = ∫ u : ℝ, φ u * φ (u + y) := by
  unfold C0C
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)
  have hu0 : u ≤ 0 := not_lt.mp hu
  have : φ u = 0 := by
    by_contra h
    have h1 := (hφ u h).1
    linarith
  rw [this, zero_mul]

/-- `J0C` as an integral over the whole line. -/
theorem J0C_eq_integral
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    J0C φ y = ∫ u : ℝ, φ u * φ (y - u) := by
  unfold J0C
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)
  have hu' : 0 < u → y < u := by
    intro h0
    by_contra hle
    exact hu ⟨h0, not_lt.mp hle⟩
  by_cases hu0 : u ≤ 0
  · have : φ u = 0 := by
      by_contra h
      have h1 := (hφ u h).1
      linarith
    rw [this, zero_mul]
  · have huy : y < u := hu' (not_le.mp hu0)
    have : φ (y - u) = 0 := by
      by_contra h
      have h1 := (hφ (y - u) h).1
      linarith
    rw [this, mul_zero]

end BandCollapse
