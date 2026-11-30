import H0Seven12
import Mathlib

/-!
# Inputs for step (e) of (7.12): Mellin inversion at integer points

Step (e) of the proof of (7.12) evaluates, on the line `Re w = 3/2`,

  (1/(2πi)) ∫_(3/2) k^(-w) H̃₀(w) dw = H₀(k),   k = 1, 2, ...

Mathlib's inverse Mellin transform (`mellinInv_mellin_eq`) gives this from continuity of
`H0C φ`, its Mellin convergence in `Re w > 0`, and vertical integrability of `H̃₀`.  This
module supplies the first two for a continuous window-supported weight `φ`:

* `continuous_C0C`, `continuous_J0C`, `continuous_H0C`: the convolutions are continuous
  (dominated convergence, with the sup bound as the dominating function);
* `mellinConvergent_H0C`: `H0C` is Mellin-convergent on `Re w > 0` (compact support and
  boundedness near `0`);
* `mellinInv_H0C_int`: the inversion identity at positive integers, with vertical
  integrability of `H̃₀` as an explicit hypothesis (supplied by the decay (7.9)).
-/

namespace BandCollapse

open MeasureTheory Filter
open scoped Topology BigOperators

/-- **`C0` is continuous** for a continuous weight bounded by `B` with integrable `‖φ‖`.
Dominated convergence with dominating function `u ↦ B ‖φ u‖` on `(0, ∞)`. -/
theorem continuous_C0C {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : Continuous (C0C φ) := by
  have hbound : Integrable (fun u : ℝ => B * ‖φ u‖) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hint.integrableOn.const_mul B
  have h := continuous_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (y u : ℝ) => φ u * φ (u + y)) (bound := fun u : ℝ => B * ‖φ u‖)
    (fun y => (hφc.mul (hφc.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (fun y => by
      filter_upwards with u
      rw [norm_mul]
      calc ‖φ u‖ * ‖φ (u + y)‖ ≤ ‖φ u‖ * B := mul_le_mul_of_nonneg_left (hB (u + y)) (norm_nonneg _)
        _ = B * ‖φ u‖ := mul_comm _ _)
    hbound
    (Eventually.of_forall (fun u => continuous_const.mul
      (hφc.comp (continuous_const.add continuous_id))))
  have heq : (fun y : ℝ => ∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y)) = C0C φ := by
    funext y
    rfl
  rwa [heq] at h

/-- **Pointwise formula for `J0` over the full half-line.**  For a window-supported `φ`,
`J0 φ y = ∫_0^∞ φ u φ (y - u) du`: beyond `u = y` the second factor vanishes. -/
theorem J0C_eq_Ioi {φ : ℝ → ℂ}
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    J0C φ y = ∫ u in Set.Ioi (0 : ℝ), φ u * φ (y - u) := by
  unfold J0C
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc (0 : ℝ) y)
    (t := Set.Ioi (0 : ℝ)) measurableSet_Ioi ?_ ?_).symm
  · intro u hu
    exact hu.1
  · intro u hu
    have hu1 : (0 : ℝ) < u := hu.1
    have hu2 : u ∉ Set.Ioc (0 : ℝ) y := hu.2
    have huy : y < u := by
      by_contra h
      exact hu2 ⟨hu1, le_of_not_gt h⟩
    have hphi : φ (y - u) = 0 := by
      by_contra hne
      have := hφ (y - u) hne
      linarith [this.1]
    rw [hphi, mul_zero]

/-- **`J0` is continuous** for a window-supported continuous bounded weight. -/
theorem continuous_J0C {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : Continuous (J0C φ) := by
  have hbound : Integrable (fun u : ℝ => B * ‖φ u‖) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hint.integrableOn.const_mul B
  have h := continuous_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (y u : ℝ) => φ u * φ (y - u)) (bound := fun u : ℝ => B * ‖φ u‖)
    (fun y => (hφc.mul (hφc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun y => by
      filter_upwards with u
      rw [norm_mul]
      calc ‖φ u‖ * ‖φ (y - u)‖ ≤ ‖φ u‖ * B := mul_le_mul_of_nonneg_left (hB (y - u)) (norm_nonneg _)
        _ = B * ‖φ u‖ := mul_comm _ _)
    hbound
    (Eventually.of_forall (fun u => continuous_const.mul
      (hφc.comp (continuous_id.sub continuous_const))))
  rw [show J0C φ = fun y : ℝ => ∫ u in Set.Ioi (0 : ℝ), φ u * φ (y - u) from
    funext (J0C_eq_Ioi hφ)]
  exact h

/-- **`H0 = 2 C0 - J0` is continuous.** -/
theorem continuous_H0C {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : Continuous (H0C φ) := by
  unfold H0C
  exact ((continuous_C0C hφc hB hBnn hint).const_mul 2).sub
    (continuous_J0C hφc hφ hB hBnn hint)

/-- **`H0C` is Mellin-convergent on `Re w > 0`.** -/
theorem mellinConvergent_H0C {φ : ℝ → ℂ} {B : ℝ} {w : ℂ} (hw : 0 < w.re)
    (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : MellinConvergent (H0C φ) w := by
  refine mellinConvergent_of_isBigO_rpow (a := w.re + 1) (b := 0)
    (((continuous_H0C hφc hφ hB hBnn hint)).locallyIntegrable.locallyIntegrableOn
      (Set.Ioi (0 : ℝ))) ?_ ?_ ?_ hw
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (4 / 3 : ℝ)] with y hy
    rw [H0C_eq_zero_of_gt hφ hy, norm_zero, one_mul]
    exact norm_nonneg _
  · linarith
  · refine Asymptotics.IsBigO.of_bound
      (max (2 * (B * ∫ u : ℝ, ‖φ u‖) + B ^ 2 * (4 / 3)) 0) ?_
    filter_upwards with y
    rw [show (-(0 : ℝ)) = 0 by norm_num, Real.rpow_zero, norm_one, mul_one]
    exact le_trans (norm_H0C_le hφc hB hBnn hφ hint y) (le_max_left _ _)

/-- **Mellin inversion for `H̃₀` at positive integers.**  On any vertical line `Re w = σ > 0`,
`mellinInv σ H̃₀ k = H0(k)` for `k ≥ 1`, given vertical integrability of `H̃₀` (supplied
by the decay estimate (7.9)). -/
theorem mellinInv_H0C_int {φ : ℝ → ℂ} {B : ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖))
    (hvert : Complex.VerticalIntegrable (Htilde0 φ) σ)
    (k : ℕ) (hk : 1 ≤ k) :
    mellinInv σ (Htilde0 φ) (k : ℝ) = H0C φ (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hconv : MellinConvergent (H0C φ) (σ : ℂ) := by
    refine mellinConvergent_H0C (w := (σ : ℂ)) ?_ hφc hφ hB hBnn hint
    simpa using hσ
  have h := mellinInv_mellin_eq σ (H0C φ) hkR hconv hvert
    ((continuous_H0C hφc hφ hB hBnn hint)).continuousAt
  exact h

/-- The preceding identity in expanded contour form. -/
theorem contour_H0C_int {φ : ℝ → ℂ} {B : ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖))
    (hvert : Complex.VerticalIntegrable (Htilde0 φ) σ)
    (k : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I))) • Htilde0 φ (σ + (t : ℂ) * Complex.I)
      = H0C φ (k : ℝ) := by
  have h := mellinInv_H0C_int hσ hφc hφ hB hBnn hint hvert k hk
  simpa only [mellinInv] using h

end BandCollapse