import CertificateRows40022To1399

/-! # Arithmetic rows 1400 through 2269 of the 40022 window -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_window_blocks rows40022From1400 on witness40022 shifts 250 250 from 1400 using
  [(52,-4082418), (42,5252213), (66,8319890), (50,7986818),
   (58,533642), (56,-4341822), (64,-1964674), (74,1148896),
   (46,-2846861), (80,6432370), (42,1357551), (60,62816),
   (54,2388720), (66,-891568), (60,-1410494)]

theorem sum40022To2269 : WindowSumBound witness40022 250 250 1 2269 188998546 189007591 :=
  windowSumBound_join (start := 1) (l := 1399) sum40022To1399 rows40022From1400

end BandCollapse
