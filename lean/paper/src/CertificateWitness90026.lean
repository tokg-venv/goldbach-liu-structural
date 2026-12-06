import CertificatePackedData

/-! # Section 7 witness at N = 90026 -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 65536 in
noncomputable def witness90026 : SectionSevenData := section_seven_data "../data/window_90026.gbw"

end BandCollapse
