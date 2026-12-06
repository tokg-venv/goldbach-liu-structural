import CertificatePackedData

/-! # Section 7 witness at N = 40022 -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 65536 in
noncomputable def witness40022 : SectionSevenData := section_seven_data "../data/window_40022.gbw"

end BandCollapse
