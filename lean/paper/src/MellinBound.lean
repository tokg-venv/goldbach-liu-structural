import MellinDecay
import ContourIntegrable

namespace BandCollapse

open MeasureTheory

/-- **A uniform `C/(1+|t|)` bound for `mellin Φ` on a line with `Re z ≥ 1`.** -/
theorem norm_mellin_le_combined {Φ : ℝ → ℂ} {M : ℝ} (hM : ∀ x : ℝ, ‖deriv Φ x‖ ≤ M)
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hΦ : ∀ x : ℝ, ‖Φ x‖ ≤ M)
    {η : ℝ} (hη : 1 ≤ η) :
    ∃ C : ℝ, ∀ t : ℝ, ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hM 0)
  let A : ℝ := M * (2 / 3 : ℝ) ^ (η - 1) * (1 / 3)
  let B : ℝ := M * (2 / 3 : ℝ) ^ η * (1 / 3)
  have hA0 : (0 : ℝ) ≤ A := by
    show (0 : ℝ) ≤ M * (2 / 3 : ℝ) ^ (η - 1) * (1 / 3)
    exact mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _)) (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := by
    show (0 : ℝ) ≤ M * (2 / 3 : ℝ) ^ η * (1 / 3)
    exact mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _)) (by norm_num)
  refine ⟨2 * (A + B), ?_⟩
  intro t
  have hzr : ((η : ℂ) + (t : ℂ) * Complex.I).re = η := by simp
  have h2 : (0 : ℝ) < 1 + |t| := by positivity
  have hAB : (0 : ℝ) ≤ A + B := add_nonneg hA0 hB0
  by_cases ht : |t| ≤ 1
  · have hconst := norm_mellin_le (Ψ := Φ) (M := M) hΦ
      (fun x hx => hts (subset_tsupport _ hx)) (z := (η : ℂ) + (t : ℂ) * Complex.I)
      (by rw [hzr]; exact hη)
    rw [show ((η : ℂ) + (t : ℂ) * Complex.I).re - 1 = η - 1 by rw [hzr]] at hconst
    have hb : (1 : ℝ) + |t| ≤ 2 := by linarith [abs_nonneg t]
    have hkey : A ≤ 2 * (A + B) / (1 + |t|) := by
      rw [le_div_iff₀ h2]
      nlinarith [hA0, hB0, hb]
    exact le_trans hconst hkey
  · push Not at ht
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at ht
      exact absurd ht (by norm_num)
    have hdec := norm_mellin_decay (Φ := Φ) (M := M) hM hts hdiff hcd (le_trans zero_le_one hη) ht0
    have hkey : B * (2 / (1 + |t|)) ≤ 2 * (A + B) / (1 + |t|) := by
      rw [show B * (2 / (1 + |t|)) = (2 * B) / (1 + |t|) by ring]
      rw [div_le_div_iff₀ h2 h2]
      nlinarith [hA0]
    have hstep : B / |t| ≤ B * (2 / (1 + |t|)) := by
      rw [show B / |t| = B * (1 / |t|) by ring]
      have hkey2 : (1 : ℝ) / |t| ≤ 2 / (1 + |t|) := by
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < |t|) h2]
        nlinarith [abs_nonneg t, ht]
      exact mul_le_mul_of_nonneg_left hkey2 hB0
    exact le_trans hdec (le_trans hstep hkey)

end BandCollapse
