import CertificateArithmetic90026
import CertificateModel90026
import CertificateUpperEnergy90026
import CertificateLowerEnergy90026
import CertificateWindowPositivity
import CertificateQuotientLower

/-! # A certified quotient and residual norm lower bound at N = 90026 -/
set_option autoImplicit false
namespace BandCollapse

theorem witness90026_quotient_gt :
    0.15354 < witness90026.quotient (1/Real.log 90026) (1/8) := by
  obtain ⟨f,g⟩ := witness90026_energies_pos (1/Real.log 90026)
  exact packed_quotient_gt_of_energy_bound (d:=witness90026) (U:=1.002491)
    (by decide) witness90026_admissible witness90026_arithmetic_enclosure.1 witness90026_model_le
    ⟨f,witness90026_lower_energy_le⟩ ⟨g,witness90026_upper_energy_le.trans (by norm_num)⟩
    (by norm_num) (by norm_num)

theorem residual_norm_gt_delta_90026 :
    deltaN 90026 < sectionSevenOperatorNorm 90026 (by norm_num; linarith [log_90026_enclosure.1]) := by
  have h : deltaN 90026 < 0.15354 := deltaN_90026_enclosure.2.trans_lt (by norm_num)
  exact h.trans (witness90026_quotient_gt.trans_le witness90026_quotient_le)

end BandCollapse
