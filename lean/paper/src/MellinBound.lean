import MellinDecay
import ContourIntegrable

namespace BandCollapse

open MeasureTheory

/-- **A uniform `C/(1+|t|)` bound for `mellin Φ` on a line with `Re z ≥ 1`.**

`norm_mellin_decay` alone only gives `C/|t|`, which is useless near `t = 0`;
`norm_mellin_le` alone only gives a constant, which does not decay.  Taking the smaller of
the two gives `C/(1+|t|)`, and that is the shape the product of the two factors in (7.8)
needs. -/
theorem norm_mellin_le_combined {Φ : ℝ → ℂ} {M : ℝ} (hM : ∀ x : ℝ, ‖deriv Φ x‖ ≤ M)
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hΦ : ∀ x : ℝ, ‖Φ x‖ ≤ M)
    {η : ℝ} (hη : 1 ≤ η) :
    ∃ C : ℝ, ∀ t : ℝ, ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) := by
  have hη0 : (0 : ℝ) ≤ η := le_trans zero_le_one hη
  refine ⟨2 * (M * (2 / 3 : ℝ) ^ η * (1 / 3)), ?_⟩
  intro t
  set C₁ : ℝ := M * (2 / 3 : ℝ) ^ η * (1 / 3) with hC₁
  have hC₁0 : (0 : ℝ) ≤ C₁ := by
    rw [hC₁]
    have : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hM 0)
    positivity
  rcases le_or_lt |t| 1 with ht | ht
  · have hconst := norm_mellin_le (Ψ := Φ) (M := M) hΦ
      (fun x hx => hts (subset_tsupport _ hx)) (z := (η : ℂ) + (t : ℂ) * Complex.I)
      (by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, sub_zero]; exact hη)
    rw [show ((η : ℂ) + (t : ℂ) * Complex.I).re - 1 = η - 1 by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, sub_zero]] at hconst
    have hb : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have h2 : (0 : ℝ) < 1 + |t| := by positivity
    have hhalf : (1 : ℝ) / 2 ≤ 1 / (1 + |t|) := by
      rw [le_div_iff₀ h2]
      nlinarith
    calc ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ := hconst
      _ = C₁ / 2 * 2 := by ring
      _ ≤ 2 * C₁ / (1 + |t|) := by
          rw [div_le_div_iff₀ (by norm_num) h2]
          nlinarith [hC₁0]
      _ = 2 * (M * (2 / 3 : ℝ) ^ η * (1 / 3)) / (1 + |t|) := by rw [hC₁]
  · have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at ht
      exact lt_irrefl _ ht
    have hdec := norm_mellin_decay (Φ := Φ) (M := M) hM hts hdiff hcd hη0 ht0
    have hb : (1 : ℝ) < 1 + |t| := by linarith
    have h2 : (0 : ℝ) < 1 + |t| := by positivity
    have hkey : 1 / |t| ≤ 2 / (1 + |t|) := by
      have ht1 : (1 : ℝ) < |t| := ht
      rw [div_le_div_iff₀ (by positivity) h2]
      nlinarith [abs_nonneg t, ht1]
    calc ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ / |t| := hdec
      _ ≤ C₁ * (2 / (1 + |t|)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hkey hC₁0
      _ = 2 * C₁ / (1 + |t|) := by ring
      _ = 2 * (M * (2 / 3 : ℝ) ^ η * (1 / 3)) / (1 + |t|) := by rw [hC₁]

end BandCollapse
