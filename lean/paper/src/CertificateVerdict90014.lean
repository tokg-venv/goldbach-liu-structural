import CertificateArithmetic90014
import CertificateModel90014
import CertificateUpperEnergy90014
import CertificateLowerEnergy90014
import CertificateWindowPositivity
import CertificateQuotientLower

/-! # A certified quotient and residual norm lower bound at N = 90014 -/
set_option autoImplicit false
namespace BandCollapse

theorem witness90014_quotient_gt :
    0.18158 < witness90014.quotient (1/Real.log 90014) (1/8) := by
  obtain ⟨f,g⟩ := witness90014_energies_pos (1/Real.log 90014)
  exact packed_quotient_gt_of_energy_bound (d:=witness90014) (U:=1.001407)
    (by decide) witness90014_admissible witness90014_arithmetic_enclosure.1 witness90014_model_le
    ⟨f,witness90014_lower_energy_le⟩ ⟨g,witness90014_upper_energy_le.trans (by norm_num)⟩
    (by norm_num) (by norm_num)

theorem residual_norm_gt_delta_90014 :
    deltaN 90014 < sectionSevenOperatorNorm 90014 (by norm_num; linarith [log_90014_enclosure.1]) := by
  have h : deltaN 90014 < 0.18158 := deltaN_90014_enclosure.2.trans_lt (by norm_num)
  exact h.trans (witness90014_quotient_gt.trans_le witness90014_quotient_le)

end BandCollapse
