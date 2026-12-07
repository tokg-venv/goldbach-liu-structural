import CertificateLowerEnergyMesh
import SectionSevenTests

/-! # Complete first-segment lower-window energy at the three archived moduli -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness40022_first_lower_cell_energy :
    witness40022.cellMass (1/Real.log 40022) true 0 ∈
      Set.Icc ((5589718935411446651:ℝ)/10^18) ((5589719822866590384:ℝ)/10^18) := by
  let m : LowerEnergyMesh := ⟨weightBase40022,346,32,7922816251426434199159046144,11884224377139650199226941440⟩
  have exp := window_exponent_40022
  exact m.checked_full_cell witness40022 0 300
    (by change 2/Real.log 40022 ∈ Set.Icc (0:ℝ) 1; constructor <;> linarith only [exp.1,exp.2])
    (by decide) weightBase40022_covers (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness90014_first_lower_cell_energy :
    witness90014.cellMass (1/Real.log 90014) true 0 ∈
      Set.Icc ((12652225488050305073:ℝ)/10^18) ((12652227464392804648:ℝ)/10^18) := by
  let m : LowerEnergyMesh := ⟨weightBase90014,346,32,7922816251426434199159046144,11884224377139650199226941440⟩
  have exp := window_exponent_90014
  exact m.checked_full_cell witness90014 0 300
    (by change 2/Real.log 90014 ∈ Set.Icc (0:ℝ) 1; constructor <;> linarith only [exp.1,exp.2])
    (by decide) weightBase90014_covers (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness90026_first_lower_cell_energy :
    witness90026.cellMass (1/Real.log 90026) true 0 ∈
      Set.Icc ((21963583956519234870:ℝ)/10^18) ((21963587387335274895:ℝ)/10^18) := by
  let m : LowerEnergyMesh := ⟨weightBase90026,346,32,7922816251426434199159046144,11884224377139650199226941440⟩
  have exp := window_exponent_90026
  exact m.checked_full_cell witness90026 0 300
    (by change 2/Real.log 90026 ∈ Set.Icc (0:ℝ) 1; constructor <;> linarith only [exp.1,exp.2])
    (by decide) weightBase90026_covers (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel)

end BandCollapse
