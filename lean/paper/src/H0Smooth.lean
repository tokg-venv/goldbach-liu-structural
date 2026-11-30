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

/-- A continuous function on `ℝ` whose support is contained in a compact set is integrable. -/
theorem integrable_of_continuous_of_support_subset {F : ℝ → ℂ} (hF : Continuous F)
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

end BandCollapse
