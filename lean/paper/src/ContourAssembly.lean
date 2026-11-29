import MellinContinuous
import BetaBound2

namespace BandCollapse

open MeasureTheory

/-- **The (7.8) contour integrand is integrable.**  Contour `s = η + i t`, other argument
`u + i (β - t)` (in the application `u = Re w - η`). -/
theorem contour_integrand_integrable {Φ : ℝ → ℂ} {M η u β C₀ : ℝ}
    (hM : ∀ x : ℝ, ‖deriv Φ x‖ ≤ M) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ M)
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ)
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hη : 1 ≤ η) (hu : 1 ≤ u)
    (hK : ∀ t : ℝ, ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖ ≤ C₀)
    (hK0 : 0 ≤ C₀)
    (hKmeas : AEStronglyMeasurable (fun t : ℝ => Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)) volume) :
    Integrable (fun t : ℝ => mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I) * mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)) := by
  have hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    fun x hx => hts (subset_tsupport _ hx)
  obtain ⟨C₁, hC₁⟩ := norm_mellin_le_combined (Φ := Φ) (M := M) hM hts hdiff hcd hMΦ hη
  obtain ⟨C₂, hC₂⟩ := norm_mellin_le_combined (Φ := Φ) (M := M) hM hts hdiff hcd hMΦ hu
  have h1 : AEStronglyMeasurable (fun t : ℝ => mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)) volume :=
    aestronglyMeasurable_mellin_vertical (Φ := Φ) (c := 1) (M := M) one_pos hsupp hcont hMΦ hη
  have h2 : AEStronglyMeasurable (fun t : ℝ => mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)) volume := by
    have hv := continuous_mellin_vertical (Φ := Φ) (c := 1) (M := M) one_pos hsupp hcont
      hMΦ (η := u) hu
    have hlin : Continuous (fun t : ℝ => β - t) := by continuity
    exact (hv.comp hlin).aestronglyMeasurable
  refine integrable_of_ae_le_inv_mul (C := |C₁| * |C₂| * C₀) (a := β) (by positivity)
    ((h1.mul h2).mul hKmeas) ?_
  filter_upwards with t
  have hpos1 : (0 : ℝ) < 1 + |t| := by positivity
  have hdiv₁ : C₁ / (1 + |t|) ≤ |C₁| / (1 + |t|) := by
    rw [div_le_div_iff₀ hpos1 hpos1]
    nlinarith [le_abs_self C₁, abs_nonneg t]
  have hdiv₂ : C₂ / (1 + |β - t|) ≤ |C₂| / (1 + |β - t|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [le_abs_self C₂, abs_nonneg (β - t)]
  have hb1 : ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |C₁| / (1 + |t|) := le_trans (hC₁ t) hdiv₁
  have hb2 : ‖mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖ ≤ |C₂| / (1 + |t - β|) := by
    simpa only [abs_sub_comm β t] using le_trans (hC₂ (β - t)) hdiv₂
  have hB1 : (0 : ℝ) ≤ |C₁| / (1 + |t|) := by positivity
  have hB2 : (0 : ℝ) ≤ |C₂| / (1 + |t - β|) := by positivity
  have hinner : ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ * ‖mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
      ≤ (|C₁| / (1 + |t|)) * (|C₂| / (1 + |t - β|)) :=
    mul_le_mul hb1 hb2 (norm_nonneg _) hB1
  have houter : ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ * ‖mellin Φ ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
      * ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
      ≤ (|C₁| / (1 + |t|)) * (|C₂| / (1 + |t - β|)) * C₀ :=
    mul_le_mul hinner (hK t) (norm_nonneg _) (mul_nonneg hB1 hB2)
  rw [norm_mul, norm_mul]
  refine le_trans houter (le_of_eq ?_)
  field_simp

end BandCollapse
