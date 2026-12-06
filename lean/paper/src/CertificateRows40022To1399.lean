import CertificateRows40022To593

/-! # Arithmetic rows 594 through 1399 of the 40022 window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_window_blocks rows40022From594 on witness40022 shifts 250 250 from 594 using
  [(38,-41419), (46,-445732), (56,607062), (54,2220480),
   (52,-512906), (44,3600017), (64,-396677), (50,1358892),
   (52,-2137960), (48,-3809405), (66,5147344), (60,-258183),
   (60,5009420), (38,1984130), (78,2683418)]

theorem sum40022To1399 : WindowSumBound witness40022 250 250 1 1399 171054967 171060997 :=
  windowSumBound_join (start := 1) (l := 593) sum40022To593 rows40022From594

end BandCollapse
