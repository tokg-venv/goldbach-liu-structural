import CertificateBlockChecker
import CertificateWitness40022

/-! # Arithmetic rows 1 through 593 of the 40022 window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_window_blocks rows40022From1 on witness40022 shifts 250 250 from 1 using
  [(19,18940818), (24,53173243), (30,31537243), (34,4775325),
   (32,745215), (40,-832106), (48,1440801), (36,566049),
   (44,20869648), (42,10140458), (40,9193180), (50,8337790),
   (48,-564152), (54,-2428238), (52,154212)]

theorem sum40022To593 : WindowSumBound witness40022 250 250 1 593 156047986 156051001 :=
  rows40022From1

end BandCollapse
