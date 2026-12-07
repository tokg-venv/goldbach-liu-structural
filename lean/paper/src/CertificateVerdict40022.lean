import CertificateArithmetic40022
import CertificateModel40022
import CertificateUpperEnergy40022
import CertificateLowerEnergy40022
import CertificateWindowPositivity
import CertificateQuotientLower

/-! # A certified quotient and residual norm lower bound at N = 40022 -/
set_option autoImplicit false
namespace BandCollapse

theorem witness40022_quotient_gt :
    0.19829 < witness40022.quotient (1/Real.log 40022) (1/8) := by
  obtain ⟨f,g⟩ := witness40022_energies_pos (1/Real.log 40022)
  exact packed_quotient_gt_of_energy_bound (d:=witness40022) (U:=1.001861)
    (by decide) witness40022_admissible witness40022_arithmetic_enclosure.1 witness40022_model_le
    ⟨f,witness40022_lower_energy_le⟩ ⟨g,witness40022_upper_energy_le.trans (by norm_num)⟩
    (by norm_num) (by norm_num)

theorem residual_norm_gt_delta_40022 :
    deltaN 40022 < sectionSevenOperatorNorm 40022 (by norm_num; linarith [log_40022_enclosure.1]) := by
  have h : deltaN 40022 < 0.19829 := deltaN_40022_enclosure.2.trans_lt (by norm_num)
  exact h.trans (witness40022_quotient_gt.trans_le witness40022_quotient_le)

end BandCollapse
