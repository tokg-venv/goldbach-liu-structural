import CertificateRows40022To2269

/-! # Arithmetic rows 2270 through 3209 of the 40022 window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_window_blocks rows40022From2270 on witness40022 shifts 250 250 from 2270 using
  [(64,-1231215), (48,2668673), (42,1833748), (80,224341),
   (76,20727), (78,3360265), (36,-1659989), (48,3221817),
   (60,149376), (56,-554339), (70,-264986), (74,-865129),
   (66,-1122981), (70,-2493066), (72,1276872)]

theorem sum40022To3209 : WindowSumBound witness40022 250 250 1 3209 193561160 193573220 :=
  windowSumBound_join (start := 1) (l := 2269) sum40022To2269 rows40022From2270

end BandCollapse
