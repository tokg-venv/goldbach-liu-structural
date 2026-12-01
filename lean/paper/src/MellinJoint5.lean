import MellinJoint4
import MellinContinuous
import MellinDecayTwo

namespace BandCollapse

open MeasureTheory

theorem contour_integrand_joint_integrable {Φ : ℝ → ℂ} {M₂ MΦ η u β C₀ : ℝ}
    (hu : 1 ≤ u) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ)
    (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hK : ∀ t : ℝ, ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖ ≤ C₀)
    (_hK0 : 0 ≤ C₀)
    (hKmeas : Measurable (fun t : ℝ => Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I))) :
    Integrable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1) * Φ p.2 * mellin Φ ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  obtain ⟨C₂, hC₂⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := u) (by linarith) hM₂ hsupp₂ hsupp
    hsupp' hdiff hcd hdiff' hcd'
  have hC₂0 : (0 : ℝ) ≤ C₂ := by
    have h := hC₂ 0
    have h' : ‖mellin Φ ((u : ℂ) + (0 : ℝ) * Complex.I)‖ ≤ C₂ := by simpa using h
    exact le_trans (norm_nonneg _) h'
  set Cx : ℝ := MΦ * max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) with hCx
  have hCx0 : (0 : ℝ) ≤ Cx := by
    have hm0 : (0 : ℝ) ≤ max ((1 / 3 : ℝ) ^ (η - 1)) ((2 / 3 : ℝ) ^ (η - 1)) :=
      le_trans (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (η - 1)) (le_max_left _ _)
    rw [hCx]
    exact mul_nonneg (le_trans (norm_nonneg _) (hMΦ 0)) hm0
  have hf : Integrable (fun t : ℝ => (C₂ * C₀) / (1 + (t - β) ^ 2)) :=
    integrable_inv_one_add_sub_sq (C₂ * C₀) β
  have hg : Integrable (fun x : ℝ => (2 * Cx) / (1 + x ^ 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := integrable_inv_one_add_sq_restrict (2 * Cx)
  have hG := Integrable.mul_prod hf hg
  have hA := aestronglyMeasurable_cpow_kernel_joint (Φ := Φ) (η := η) hcont
  have hv := continuous_mellin_vertical (Φ := Φ) (c := 1) (M := MΦ) one_pos hsupp hcont hMΦ hu
  have hβc : Continuous (fun p : ℝ × ℝ => (β - p.1 : ℝ)) := by continuity
  have hB : AEStronglyMeasurable (fun p : ℝ × ℝ => mellin Φ ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (hv.comp hβc).aestronglyMeasurable
  have hC : AEStronglyMeasurable (fun p : ℝ × ℝ => Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (hKmeas.comp measurable_fst).aestronglyMeasurable
  have hmeasF : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((η : ℂ) + (p.1 : ℂ) * Complex.I) - 1) * Φ p.2 * mellin Φ ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (hA.mul hB).mul hC
  refine hG.mono' hmeasF (Filter.Eventually.of_forall ?_)
  rintro ⟨t, x⟩
  show ‖(x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x * mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
      ≤ (C₂ * C₀) / (1 + (t - β) ^ 2) * ((2 * Cx) / (1 + x ^ 2))
  have hA' : ‖(x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x‖ ≤ (2 * Cx) / (1 + x ^ 2) := by
    simpa only [hCx] using norm_cpow_mul_Phi_le (Φ := Φ) (MΦ := MΦ) (η := η) hMΦ hsupp t x
  have hB' := hC₂ (β - t)
  have hC' := hK t
  have hgx : (0 : ℝ) ≤ (2 * Cx) / (1 + x ^ 2) := div_nonneg (by linarith) (by positivity)
  have hBt : (0 : ℝ) ≤ C₂ / (1 + (β - t) ^ 2) := div_nonneg hC₂0 (by positivity)
  rw [norm_mul, norm_mul]
  have h2 : ‖(x : ℂ) ^ (((η : ℂ) + (t : ℂ) * Complex.I) - 1) * Φ x‖ * ‖mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
      * ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
      ≤ (2 * Cx) / (1 + x ^ 2) * (C₂ / (1 + (β - t) ^ 2)) * C₀ := by
    refine mul_le_mul ?_ hC' (norm_nonneg _) (mul_nonneg hgx hBt)
    exact mul_le_mul hA' hB' (norm_nonneg _) hgx
  refine le_trans h2 (le_of_eq ?_)
  field_simp
  ring

end BandCollapse
