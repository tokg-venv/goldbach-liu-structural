import CertificateEnergyChecker
import CertificateEnergyTables
import SectionSevenTests

/-! # Verified lower energy of the N = 90014 numerical window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_energy_blocks lowerMass90014 on witness90014 with grid_supports_90014 witness90014_admissible lower true using
  [(512,87236713160399376644), (512,34609951360546673807), (512,1073884496342342864), (512,3706010310521006889),
   (512,4626429753173435407), (512,4091391423923958778), (512,5274082235920052489), (512,4510669571853604233),
   (512,2807770855915160986), (512,2478980643449206434), (512,1120257428724915126), (512,1480446807207783597),
   (512,1960780524109494182), (512,1222581222497070849), (512,1205448362162782807), (512,970365024335365308),
   (512,597371700363709482), (445,445693517360515775)]

theorem witness90014_lower_energy_le :
    witness90014.lowerEnergy (1/Real.log 90014) (1/8) ≤ 1.001407 := by
  have h := lowerEnergy_le_of_cap (d:=witness90014) (by decide) witness90014_admissible (by decide)
    lowerMass90014
  apply h.trans
  rw [show witness90014.modulus=90014 by rfl]
  norm_num

end BandCollapse
