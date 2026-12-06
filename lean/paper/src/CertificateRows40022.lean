import CertificateRows40022To3209

/-! # Arithmetic rows 3210 through 4001 of the 40022 window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_window_blocks rows40022From3210 on witness40022 shifts 250 250 from 3210 using
  [(62,-473160), (60,1162518), (60,414985), (76,-180674),
   (62,-424024), (52,218134), (56,-695152), (64,344569),
   (66,349049), (66,-214966), (74,85183), (40,156057),
   (54,653)]

theorem sum40022 : WindowSumBound witness40022 250 250 1 4001 194303032 194317705 :=
  windowSumBound_join (start := 1) (l := 3209) sum40022To3209 rows40022From3210

end BandCollapse
