import MellinJoint7
import MellinJoint6b
import ContourFubini

namespace BandCollapse

open MeasureTheory

theorem contour_exchange_y {Φ : ℝ → ℂ} {MΦ u β η C₀ a b : ℝ}
    (hab : a ≤ b) (_hu : 1 ≤ u) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hK : ∀ t : ℝ, ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖ ≤ C₀)
    (hK0 : 0 ≤ C₀)
    (hKmeas : Measurable (fun t : ℝ => Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I))) :
    (∫ t in a..b, ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) - 1) * Φ y * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I))
      = ∫ y in Set.Ioi (0 : ℝ), ∫ t in a..b, (y : ℂ) ^ (((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) - 1) * Φ y * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) := by
  have hCy0 : (0 : ℝ) ≤ (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1))) := by
    refine mul_nonneg (le_trans (norm_nonneg _) (hMΦ 0)) ?_
    exact le_trans (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (u - 1)) (le_max_left _ _)
  have hfin : volume (Set.Ioc a b) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc a b)) :=
    integrableOn_const hfin (by simp)
  have hconst : Integrable (fun t : ℝ => 2 * C₀) (volume.restrict (Set.Ioc a b)) := by
    simpa using hone.const_mul (2 * C₀)
  have hweight : Integrable (fun t : ℝ => C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + t ^ 2))
      (volume.restrict (Set.Ioc a b)) := by
    have h := (integrable_inv_one_add_sq.const_mul (C₀ * (1 + (max (|a|) (|b|)) ^ 2))).mono_measure
      (Measure.restrict_le_self (s := Set.Ioc a b))
    simpa only [div_eq_mul_inv, mul_assoc] using h
  have hwA : Integrable (fun t : ℝ => 2 * C₀ + C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + t ^ 2))
      (volume.restrict (Set.Ioc a b)) := by
    refine (hconst.add hweight).congr (Filter.Eventually.of_forall ?_)
    intro t
    simp only [Pi.add_apply, div_eq_mul_inv, mul_assoc, add_comm]
  have hg2 : Integrable (fun y : ℝ => (2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + y ^ 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := integrable_inv_one_add_sq_restrict (2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1))))
  have hle : ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ))))
      ≤ ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Measure.prod_mono (Measure.restrict_le_self (s := Set.Ioc a b)) le_rfl
  have hG : Integrable (fun p : ℝ × ℝ => (2 * C₀ + C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + p.1 ^ 2))
      * ((2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + p.2 ^ 2)))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mul_prod hwA hg2
  have hAmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) - 1) * Φ p.2 * Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have h1 := aestronglyMeasurable_cpow_kernel_gen
      (g := fun p : ℝ × ℝ => (u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) (by continuity) hcont
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (hKmeas.comp measurable_fst).aestronglyMeasurable
    exact h1.mul h2
  have hmeasF : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) - 1) * Φ p.2 * Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    hAmeas.mono_measure hle
  have hb : ∀ p : ℝ × ℝ,
      ‖(p.2 : ℂ) ^ (((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) - 1) * Φ p.2 * Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I)‖
        ≤ (2 * C₀ + C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + p.1 ^ 2)) * ((2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + p.2 ^ 2)) := by
    rintro ⟨t, y⟩
    show ‖(y : ℂ) ^ (((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) - 1) * Φ y * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
        ≤ (2 * C₀ + C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + t ^ 2)) * ((2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + y ^ 2))
    have hz : (((((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)) - 1)).re = u - 1 := by
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    have hYb := norm_cpow_mul_Phi_le' (Φ := Φ) (MΦ := MΦ) (η := u) hMΦ hsupp hz y
    have hKb := hK t
    have hgy0 : (0 : ℝ) ≤ (2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + y ^ 2) :=
      div_nonneg (mul_nonneg (by norm_num) hCy0) (by positivity)
    have htw : C₀ ≤ 2 * C₀ + C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + t ^ 2) := by
      have h1 : (0 : ℝ) ≤ C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + t ^ 2) := by
        have h2 : (0 : ℝ) ≤ (1 + (max (|a|) (|b|)) ^ 2) := by
          have : (0 : ℝ) ≤ (max (|a|) (|b|)) ^ 2 := sq_nonneg _
          linarith
        exact div_nonneg (mul_nonneg hK0 h2) (by positivity)
      linarith
    rw [norm_mul]
    calc ‖(y : ℂ) ^ (((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I) - 1) * Φ y‖ * ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) ((u : ℂ) + ((β - t : ℝ) : ℂ) * Complex.I)‖
        ≤ ((2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + y ^ 2)) * C₀ :=
          mul_le_mul hYb hKb (norm_nonneg _) hgy0
      _ = C₀ * ((2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + y ^ 2)) := by ring
      _ ≤ (2 * C₀ + C₀ * (1 + (max (|a|) (|b|)) ^ 2) / (1 + t ^ 2)) * ((2 * (MΦ * max ((1 / 3 : ℝ) ^ (u - 1)) ((2 / 3 : ℝ) ^ (u - 1)))) / (1 + y ^ 2)) := by
          exact mul_le_mul_of_nonneg_right htw hgy0
  have hjoint : Integrable (fun p : ℝ × ℝ =>
      (p.2 : ℂ) ^ (((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I) - 1) * Φ p.2 * Kminus ((η : ℂ) + (p.1 : ℂ) * Complex.I) ((u : ℂ) + ((β - p.1 : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mono' hG hmeasF (Filter.Eventually.of_forall hb)
  exact contour_swap_integral hab hjoint

end BandCollapse
