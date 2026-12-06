import CertificateComponents

/-! # A strictly positive numerical lower bound on the archived test quotient -/
set_option autoImplicit false
namespace BandCollapse

/-- A common upper bound for the two energies bounds their geometric mean.
All inputs refer to the signed components of the same archived window. -/
theorem packed_quotient_gt_of_energy_bound {d : SectionSevenData} (hn : 0<d.modulus)
    (adm : d.admissible=true) {α β A M U q : ℝ} (ha : A≤d.arithmetic) (hm : d.model≤M)
    (hf : d.lowerEnergy α β ∈ Set.Ioc 0 U) (hg : d.upperEnergy α β ∈ Set.Ioc 0 U)
    (hq : 0≤q) (test : q*U < A-M) : q < d.quotient α β := by
  rw [packed_quotient_eq_components d hn adm]
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hf.1 hg.1))).mpr
  have hu := hf.1.le.trans hf.2
  have prod := mul_le_mul hf.2 hg.2 hg.1.le hu
  have root := Real.sqrt_le_sqrt prod
  rw [Real.sqrt_mul_self hu] at root
  exact (mul_le_mul_of_nonneg_left root hq).trans_lt (test.trans_le ((sub_le_sub ha hm).trans (le_abs_self _)))

end BandCollapse
