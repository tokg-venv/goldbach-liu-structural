import BetaBound2
import IntervalIBP2

namespace BandCollapse

open MeasureTheory

/-- **Explicit `1/|t|` decay of the Mellin transform on a vertical line.** -/
theorem norm_mellin_decay {Φ : ℝ → ℂ} {M : ℝ} (hM : ∀ x : ℝ, ‖deriv Φ x‖ ≤ M)
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    {η : ℝ} (hη : 0 ≤ η) {t : ℝ} (ht : t ≠ 0) :
    ‖mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ M * (2 / 3 : ℝ) ^ η * (1 / 3) / |t| := by
  set s : ℂ := (η : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = η := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := fun x hx => hts (subset_tsupport _ hx)
  have hdec := mellin_deriv_decay_one (Φ := Φ) (s := s) (by
    intro h0
    rw [h0] at him
    exact ht him.symm) hsupp hdiff hcd
  rw [hdec]
  have hsnorm : |t| ≤ ‖s‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm s
  have hpos : (0 : ℝ) < |t| := abs_pos.mpr ht
  have hs0 : (0 : ℝ) < ‖s‖ := lt_of_lt_of_le hpos hsnorm
  have h1 : ‖s‖⁻¹ ≤ |t|⁻¹ := by
    rw [inv_le_inv₀ hs0 hpos]
    exact hsnorm
  have hC : (0 : ℝ) ≤ M * (2 / 3 : ℝ) ^ η * (1 / 3) :=
    mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _)) (by norm_num)
  have hnorm := norm_mellin_le (Ψ := deriv Φ) (M := M) hM
    (support_iterate_deriv_subset hts 1)
    (z := s + 1) (by rw [Complex.add_re, Complex.one_re, hre]; linarith)
  rw [show (s + 1).re - 1 = η by rw [Complex.add_re, Complex.one_re, hre]; ring] at hnorm
  calc ‖s‖⁻¹ * ‖mellin (deriv Φ) (s + 1)‖
      ≤ ‖s‖⁻¹ * (M * (2 / 3 : ℝ) ^ η * (1 / 3)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ |t|⁻¹ * (M * (2 / 3 : ℝ) ^ η * (1 / 3)) := mul_le_mul_of_nonneg_right h1 hC
    _ = M * (2 / 3 : ℝ) ^ η * (1 / 3) / |t| := by
        rw [div_eq_mul_inv]
        ring

end BandCollapse
