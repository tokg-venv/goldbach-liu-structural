import SectionSevenOriginalNorm
import CertificateVerdict90014
import CertificateVerdict90026

/-! # Finite counterexamples to the original quaternion spectral predicates -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

theorem deltaN_eq_original_scale (N : ℕ) : deltaN N = spectralScale N := by
  rw [deltaN,spectralScale,singularSeries_eq_original]
  rfl

private theorem original_line {N : ℕ} (h : 8<Real.log (N:ℝ)) : alpha N<beta :=
  one_div_lt_one_div_of_lt (by norm_num) h

/-- A certified Section 7 lower bound contradicts the original quaternion
condition at this modulus. An eligible left boundary is part of the result. -/
theorem original_R_fails_of_sectionSeven {N : ℕ} [NeZero N] (he : Even N) (hlog : 10<Real.log (N:ℝ))
    (failure : deltaN N < sectionSevenOperatorNorm N (lt_trans (by norm_num : (8:ℝ)<10) hlog)) :
    ∃ ha : alpha N<beta, ¬ SpectralR N (alpha N) ha := by
  have pos : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have big := (Real.lt_log_iff_exp_lt pos).mp hlog
  have large := large_parameters big
  have h8 := lt_trans (by norm_num : (8:ℝ)<10) hlog
  have ha := original_line h8
  refine ⟨ha,?_⟩
  intro ok
  have cap := (theorem_6_1 N he big (GoldbachSpectral435.Unconditional.local_GRH N) ha).1.mp ok
  exact (not_lt_of_ge cap) ((deltaN_eq_original_scale N) ▸ failure.trans_le (sectionSevenOperatorNorm_le_original large.1 h8))

theorem original_R_fails_90014 : ∃ ha : alpha 90014<beta, ¬ SpectralR 90014 (alpha 90014) ha :=
  original_R_fails_of_sectionSeven (by decide) (by change 10 < Real.log (90014 : ℝ); linarith [log_90014_enclosure.1]) residual_norm_gt_delta_90014

theorem original_R_fails_90026 : ∃ ha : alpha 90026<beta, ¬ SpectralR 90026 (alpha 90026) ha :=
  original_R_fails_of_sectionSeven (by decide) (by change 10 < Real.log (90026 : ℝ); linarith [log_90026_enclosure.1]) residual_norm_gt_delta_90026

/-- The same archived lower bound at 90014 also excludes the original
zero-free predicate at width 1/4. -/
theorem original_quarter_width_fails_90014 :
    ∃ ha : alpha 90014<beta, ¬ SpectralZeroFree 90014 (alpha 90014) ha (1/4) := by
  have lg : 10<Real.log (90014:ℝ) := by linarith [log_90014_enclosure.1]
  have h8 := lt_trans (by norm_num : (8:ℝ)<10) lg
  have big := (Real.lt_log_iff_exp_lt (by norm_num : 0<(90014:ℝ))).mp lg
  let ha := original_line (N:=90014) h8
  refine ⟨ha,?_⟩
  intro ok
  have cap := ((theorem_6_1 90014 (by decide) (by exact_mod_cast big)
    (GoldbachSpectral435.Unconditional.local_GRH 90014) ha).2.1 (1/4) (by norm_num) (by norm_num)).mp ok
  have low : 0.18158 < ‖residualOperator ha 90014‖ :=
    witness90014_quotient_gt.trans_le (witness90014_quotient_le.trans (sectionSevenOperatorNorm_le_original (by decide) h8))
  have root : (0.41:ℝ)<Real.sqrt ((1/4)*(1-1/4)) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [← deltaN_eq_original_scale] at cap
  have scaled := (le_div_iff₀ (by positivity : 0<2*Real.sqrt ((1/4)*(1-1/4:ℝ)))).mp cap
  have product := mul_lt_mul_of_pos_left root (by linarith only [low] : 0<‖residualOperator ha 90014‖)
  nlinarith only [scaled,product,low,deltaN_90014_enclosure.2]

end BandCollapse
