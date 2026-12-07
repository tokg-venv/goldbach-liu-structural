import CertificateVerdict40022
import CertificateVerdict90014
import CertificateVerdict90026
import Critical
import SectionSevenOriginalCases

/-! # The residual hypothesis on the even moduli N > exp(10) -/
set_option autoImplicit false
namespace BandCollapse

/-- At the original spectral function and eligible left boundary the 40022
window violates the quaternion criterion. -/
theorem original_R_fails_40022 : ∃ ha : ConditionalGoldbach.alpha 40022 < ConditionalGoldbach.beta,
    ¬ ConditionalGoldbach.SpectralR 40022 (ConditionalGoldbach.alpha 40022) ha :=
  original_R_fails_of_sectionSeven (by decide)
    (by change 10 < Real.log (40022 : ℝ); linarith [log_40022_enclosure.1])
    residual_norm_gt_delta_40022

/-- All three archived moduli violate the spectral hypothesis (R). -/
theorem archived_windows_refute_IsR :
    (¬ IsR (sectionSevenOperatorNorm 40022 (by norm_num; linarith [log_40022_enclosure.1]) / deltaN 40022)) ∧
    (¬ IsR (sectionSevenOperatorNorm 90014 (by norm_num; linarith [log_90014_enclosure.1]) / deltaN 90014)) ∧
    (¬ IsR (sectionSevenOperatorNorm 90026 (by norm_num; linarith [log_90026_enclosure.1]) / deltaN 90026)) := by
  have fail {T δ : ℝ} (hpos : 0<δ) (h : δ<T) : ¬ IsR (T/δ) := by
    exact not_le_of_gt ((one_lt_div hpos).mpr h)
  exact ⟨fail (by linarith [deltaN_40022_enclosure.1]) residual_norm_gt_delta_40022,
    fail (by linarith [deltaN_90014_enclosure.1]) residual_norm_gt_delta_90014,
    fail (by linarith [deltaN_90026_enclosure.1]) residual_norm_gt_delta_90026⟩

/-- At the single admissible value η = 1/4, the same N = 90014 witness
also violates the weaker scalar inequality. This fixes η at that modulus. -/
theorem not_IsS_at_quarter_90014 :
    ¬ IsS (sectionSevenOperatorNorm 90014 (by norm_num; linarith [log_90014_enclosure.1]) /
      deltaN 90014) (1/4) := by
  let T := sectionSevenOperatorNorm 90014 (by norm_num; linarith [log_90014_enclosure.1])
  have δpos : 0 < deltaN 90014 := lt_of_lt_of_le (by norm_num) deltaN_90014_enclosure.1
  have low : (0.18158:ℝ) < T := witness90014_quotient_gt.trans_le witness90014_quotient_le
  have ratio : (1.2:ℝ) < T/deltaN 90014 := (lt_div_iff₀ δpos).mpr
    (by linarith only [low,deltaN_90014_enclosure.2])
  have pos : 0 < T/deltaN 90014 := lt_trans (by norm_num) ratio
  intro h
  have hs : T/deltaN 90014 ≤ Theta ((1/2:ℝ)^2) := by
    rw [show (1/2:ℝ)^2=1/4 by norm_num]
    exact h
  have sqle := (le_Theta_iff pos (by norm_num : (0:ℝ)<1/2) (by norm_num)).mp hs
  have sqlt := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤1.2) pos.le).mpr ratio
  linarith only [sqle,sqlt]

/-- The universal bound from the explicit lower threshold fails at N = 90014. -/
theorem not_uniform_residual_bound :
    ¬ (∀ (N : ℕ) [NeZero N], Even N → ∀ h : 10<Real.log (N:ℝ),
      sectionSevenOperatorNorm N (lt_trans (by norm_num : (8:ℝ)<10) h) ≤ deltaN N) := by
  intro h
  have h10 : 10 < Real.log (90014:ℝ) := by linarith [log_90014_enclosure.1]
  exact (not_le_of_gt residual_norm_gt_delta_90014) (h 90014 (by decide) h10)
end BandCollapse
