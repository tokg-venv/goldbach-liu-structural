import CertificateEnergyChecker
import CertificateEnergyTables
import SectionSevenTests

/-! # Verified lower energy of the N = 40022 numerical window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_energy_blocks lowerMass40022 on witness40022 with grid_supports_40022 witness40022_admissible lower true using
  [(512,43817108055829877433), (512,14119970497405543162), (512,335847986391859030), (512,2683560558947479778),
   (512,2789474211285015380), (512,4002716700960636888), (512,1799021942316758850), (512,1155150644694664457),
   (54,210073479413473581)]

theorem witness40022_lower_energy_le :
    witness40022.lowerEnergy (1/Real.log 40022) (1/8) ≤ 1.001861 := by
  have h := lowerEnergy_le_of_cap (d:=witness40022) (by decide) witness40022_admissible (by decide)
    lowerMass40022
  apply h.trans
  rw [show witness40022.modulus=40022 by rfl]
  norm_num

end BandCollapse
