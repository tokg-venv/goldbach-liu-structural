import CertificateModelPartitionRun

/-! # Signed integration of shift 1 at N = 40022 through common cell 64 -/
set_option autoImplicit false
namespace BandCollapse

private theorem emptyModelPrefix40022 : ModelPrefixBound witness40022 1 (3602879701896397/1441944514292975927296:ℚ) 0 0 :=
  empty_model_prefix witness40022 1 (by decide +kernel)

set_option Elab.async false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
certify_signed_shift modelPrefix40022Through64 on witness40022 with witness40022_admissible
  shift 1 from emptyModelPrefix40022 at 3602879701896397/1441944514292975927296 totals 0 0 using
  [(32, 0, 2015, 2014, 676012933469/4503599627370496, 68524976028127112, 68524976028127144),
   (32, 27, 2017, 2011, 1577363511429/4503599627370496, 235978235229248036, 235978235229248068)]

end BandCollapse
