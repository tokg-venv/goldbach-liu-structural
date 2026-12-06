import CertificateEnergyChecker
import CertificateEnergyTables
import SectionSevenTests

/-! # Verified lower energy of the N = 90026 numerical window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_energy_blocks lowerMass90026 on witness90026 with grid_supports_90026 witness90026_admissible lower true using
  [(512,126358838999628026280), (512,18805132664624334630), (512,2832993555441056858), (512,2917249762252443480),
   (512,426454043724549896), (512,61938968354822379), (512,321954523324138584), (512,890272462824607843),
   (512,1145504943944107206), (512,155560606344384418), (512,11761081135148046), (512,271664866031907502),
   (512,610860928213715708), (512,883212815282205758), (512,569816192636603047), (512,1061374804081644167),
   (512,918409076881293916), (447,1369750066848525418)]

theorem witness90026_lower_energy_le :
    witness90026.lowerEnergy (1/Real.log 90026) (1/8) ≤ 1.002491 := by
  have h := lowerEnergy_le_of_cap (d:=witness90026) (by decide) witness90026_admissible (by decide)
    lowerMass90026
  apply h.trans
  rw [show witness90026.modulus=90026 by rfl]
  norm_num

end BandCollapse
