import H0Basic

namespace BandCollapse

open MeasureTheory

/-!
# Smoothness of the model function `H0C`

Because the model function `φ` is supported in `(1/3, 2/3)` (and hence away from `0`), the
two convolutions `C0C` and `J0C` can both be written as integrals over the whole line.  After
the substitution `u ↦ -u` in `J0C` this gives the correlation form

  `H0C φ y = ∫ u, (2 φ u - φ (-u)) φ (u + y)`,

which is the starting point for differentiating `H0C` under the integral sign up to order six
(needed for (7.9)).
-/

variable {φ : ℝ → ℂ}

/-- A continuous function on `ℝ` with values in a normed real space, whose support is
contained in a compact set, is integrable. -/
theorem integrable_of_continuous_of_support_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {F : ℝ → E} (hF : Continuous F)
    {K : Set ℝ} (hK : IsCompact K) (hsupp : Function.support F ⊆ K) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK hsupp)

/-- Integrability of `u ↦ f u * g (u + y)` when `f` is supported in `(1/3, 2/3)`
and both factors are continuous. -/
theorem integrable_mul_shift_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ u : ℝ, f u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    Integrable (fun u : ℝ => f u * g (u + y)) := by
  have hcont : Continuous fun u : ℝ => f u * g (u + y) :=
    hf.mul (hg.comp (continuous_id.add continuous_const))
  refine integrable_of_continuous_of_support_subset hcont (K := Set.Icc (1 / 3 : ℝ) (2 / 3))
    isCompact_Icc ?_
  intro u hu
  have hne : f u * g (u + y) ≠ 0 := Function.mem_support.mp hu
  have hfu : f u ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have h1 := hf0 u hfu
  exact ⟨h1.1.le, h1.2.le⟩

/-- Integrability of `u ↦ f (-u) * g (u + y)` when `f` is supported in `(1/3, 2/3)`. -/
theorem integrable_mul_shift_add_neg {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ u : ℝ, f u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    Integrable (fun u : ℝ => f (-u) * g (u + y)) := by
  have hcont : Continuous fun u : ℝ => f (-u) * g (u + y) :=
    (hf.comp continuous_neg).mul (hg.comp (continuous_id.add continuous_const))
  refine integrable_of_continuous_of_support_subset hcont
    (K := Set.Icc (-(2 / 3) : ℝ) (-(1 / 3))) isCompact_Icc ?_
  intro u hu
  have hne : f (-u) * g (u + y) ≠ 0 := Function.mem_support.mp hu
  have hfu : f (-u) ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have h1 := hf0 (-u) hfu
  constructor <;> linarith [h1.1, h1.2]

/-- **Correlation form of `H0C`.**  For `φ` supported in `(1/3, 2/3)` and continuous,
  `H0C φ y = ∫ u, (2 φ u - φ (-u)) φ (u + y)`. -/
theorem H0C_eq_integral_cross
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (hφc : Continuous φ)
    (y : ℝ) :
    H0C φ y = ∫ u : ℝ, (2 * φ u - φ (-u)) * φ (u + y) := by
  have hC := C0C_eq_integral hφ y
  have hJ := J0C_eq_integral hφ y
  have hneg : (∫ u : ℝ, φ u * φ (y - u)) = ∫ v : ℝ, φ (-v) * φ (y + v) := by
    have hg : (fun u : ℝ => φ u * φ (y - u))
        = fun u => (fun v : ℝ => φ (-v) * φ (y + v)) (-u) := by
      funext u
      simp only [neg_neg, sub_eq_add_neg]
    rw [hg]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      measurableEmbedding_neg (fun v : ℝ => φ (-v) * φ (y + v))
  have hI1 : Integrable (fun u : ℝ => φ u * φ (u + y)) :=
    integrable_mul_shift_add hφc hφc hφ y
  have hI2 : Integrable (fun u : ℝ => φ (-u) * φ (u + y)) :=
    integrable_mul_shift_add_neg hφc hφc hφ y
  have hpt : (fun u : ℝ => (2 * φ u - φ (-u)) * φ (u + y))
      = fun u => 2 * (φ u * φ (u + y)) - φ (-u) * φ (u + y) := by
    funext u
    ring
  have hsplit : (∫ u : ℝ, (2 * φ u - φ (-u)) * φ (u + y))
      = 2 * (∫ u : ℝ, φ u * φ (u + y)) - ∫ u : ℝ, φ (-u) * φ (u + y) := by
    rw [hpt, MeasureTheory.integral_sub]
    · rw [MeasureTheory.integral_const_mul]
    · exact hI1.const_mul 2
    · exact hI2
  have hI2' : (∫ u : ℝ, φ (-u) * φ (u + y)) = ∫ v : ℝ, φ (-v) * φ (y + v) := by
    refine integral_congr_ae ?_
    filter_upwards with u
    rw [add_comm]
  unfold H0C
  rw [hC, hJ, hneg, hsplit, hI2']

/-! ### Derivatives of `H0C`

The correlation form is differentiated under the integral sign.  `H0Deriv φ n y` is
`∫ u, (2 φ u - φ (-u)) · φ⁽ⁿ⁾(u + y)`, and `H0C φ = H0Deriv φ 0`.  Differentiating a further
time just moves one more derivative onto `φ`. -/

/-- The `n`-th derivative of `H0C`, written as an integral. -/
noncomputable def H0Deriv (φ : ℝ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  ∫ u : ℝ, (2 * φ u - φ (-u)) * (deriv^[n]) φ (u + y)

/-- `H0C = H0Deriv 0`. -/
theorem H0C_eq_H0Deriv_zero
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (hφc : Continuous φ)
    (y : ℝ) : H0C φ y = H0Deriv φ 0 y := by
  rw [H0C_eq_integral_cross hφ hφc y]
  rfl

/-- The support of the constant-in-`y` factor `u ↦ 2 φ u - φ (-u)`. -/
theorem support_two_mul_sub_subset
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Function.support (fun u : ℝ => 2 * φ u - φ (-u)) ⊆ Set.Icc (-(2 / 3) : ℝ) (2 / 3) := by
  intro u hu
  have hcne : 2 * φ u - φ (-u) ≠ 0 := Function.mem_support.mp hu
  have hdisj : φ u ≠ 0 ∨ φ (-u) ≠ 0 := by
    by_contra h
    push Not at h
    exact hcne (by rw [h.1, h.2]; ring)
  rcases hdisj with h1 | h1
  · have h2 := hφ u h1
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · have h2 := hφ (-u) h1
    constructor <;> linarith [h2.1, h2.2]

/-- Integrability of the `n`-th derivative integrand. -/
theorem integrable_H0Deriv_integrand
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (hφc : Continuous φ)
    {n : ℕ} (hcontn : Continuous (fun x : ℝ => (deriv^[n]) φ x)) (y : ℝ) :
    Integrable (fun u : ℝ => (2 * φ u - φ (-u)) * (deriv^[n]) φ (u + y)) := by
  have hc : Continuous fun u : ℝ => 2 * φ u - φ (-u) :=
    (continuous_const.mul hφc).sub (hφc.comp continuous_neg)
  have hcont : Continuous fun u : ℝ => (2 * φ u - φ (-u)) * (deriv^[n]) φ (u + y) :=
    hc.mul (hcontn.comp (continuous_id.add continuous_const))
  refine integrable_of_continuous_of_support_subset hcont (K := Set.Icc (-(2 / 3) : ℝ) (2 / 3))
    isCompact_Icc ?_
  intro u hu
  have hne : (2 * φ u - φ (-u)) * (deriv^[n]) φ (u + y) ≠ 0 := Function.mem_support.mp hu
  have hcne : 2 * φ u - φ (-u) ≠ 0 := fun h => hne (by rw [h, zero_mul])
  exact support_two_mul_sub_subset hφ (Function.mem_support.mpr hcne)

/-- **Derivative of `H0Deriv`**: differentiating under the integral sign moves one more
derivative onto `φ`.  Hypotheses: the derivative chain for `φ` up to order `n`, continuity
up to order `n + 1`, and uniform bounds up to order `n + 1`. -/
theorem H0Deriv_hasDerivAt
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (hφc : Continuous φ)
    {n : ℕ}
    (hder : ∀ k : ℕ, k ≤ n → ∀ y : ℝ,
      HasDerivAt (fun x : ℝ => (deriv^[k]) φ x) ((deriv^[k + 1]) φ y) y)
    (hcont : ∀ k : ℕ, k ≤ n + 1 → Continuous (fun x : ℝ => (deriv^[k]) φ x))
    (hbound : ∀ k : ℕ, k ≤ n + 1 → ∃ M : ℝ, ∀ u : ℝ, ‖(deriv^[k]) φ u‖ ≤ M)
    (y : ℝ) :
    HasDerivAt (fun z : ℝ => H0Deriv φ n z) (H0Deriv φ (n + 1) y) y := by
  have hc : Continuous fun u : ℝ => 2 * φ u - φ (-u) :=
    (continuous_const.mul hφc).sub (hφc.comp continuous_neg)
  have hc_int : Integrable (fun u : ℝ => 2 * φ u - φ (-u)) :=
    integrable_of_continuous_of_support_subset hc isCompact_Icc (support_two_mul_sub_subset hφ)
  obtain ⟨M, hM⟩ := hbound (n + 1) le_rfl
  have hcontn : Continuous (fun x : ℝ => (deriv^[n]) φ x) := hcont n (by omega)
  have hcontn1 : Continuous (fun x : ℝ => (deriv^[n + 1]) φ x) := hcont (n + 1) le_rfl
  have hbound_int : Integrable (fun u : ℝ => ‖2 * φ u - φ (-u)‖ * M) :=
    hc_int.norm.mul_const M
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (x₀ := y) (μ := (volume : Measure ℝ))
    (F := fun z u => (2 * φ u - φ (-u)) * (deriv^[n]) φ (u + z))
    (F' := fun z u => (2 * φ u - φ (-u)) * (deriv^[n + 1]) φ (u + z))
    (bound := fun u => ‖2 * φ u - φ (-u)‖ * M)
    (Filter.univ_mem)
    (Filter.Eventually.of_forall (fun z => by
      have hz : Continuous fun u : ℝ => (2 * φ u - φ (-u)) * (deriv^[n]) φ (u + z) :=
        hc.mul (hcontn.comp (continuous_id.add continuous_const))
      exact hz.aestronglyMeasurable))
    (integrable_H0Deriv_integrand hφ hφc hcontn y)
    ((hc.mul (hcontn1.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (by
      filter_upwards with u
      intro z _hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (u + z)) (norm_nonneg _))
    hbound_int
    (by
      filter_upwards with u
      intro z _hz
      have h1 : HasDerivAt (fun w : ℝ => u + w) 1 z := (hasDerivAt_id z).const_add u
      have h2 : HasDerivAt (fun x : ℝ => (deriv^[n]) φ x)
          ((deriv^[n + 1]) φ (u + z)) (u + z) :=
        hder n le_rfl (u + z)
      have h3 : HasDerivAt ((fun x : ℝ => (deriv^[n]) φ x) ∘ (fun w : ℝ => u + w))
          ((deriv^[n + 1]) φ (u + z)) z := by
        simpa only [one_smul] using h2.scomp z h1
      simpa only [Function.comp_apply, mul_one] using h3.const_mul (2 * φ u - φ (-u)))
  exact hmain.2



end BandCollapse
