import CertificatePositiveEnergies
import SectionSevenTests

/-! # Positive denominators of the archived Section 7 witnesses -/
namespace BandCollapse

theorem witness40022_energies_pos (α : ℝ) :
    0 < witness40022.lowerEnergy α (1/8) ∧ 0 < witness40022.upperEnergy α (1/8) :=
  packed_energies_pos_of_first_cell (d:=witness40022) (by decide) witness40022_admissible α
    (by decide +kernel) (by decide +kernel)

theorem witness90014_energies_pos (α : ℝ) :
    0 < witness90014.lowerEnergy α (1/8) ∧ 0 < witness90014.upperEnergy α (1/8) :=
  packed_energies_pos_of_first_cell (d:=witness90014) (by decide) witness90014_admissible α
    (by decide +kernel) (by decide +kernel)

theorem witness90026_energies_pos (α : ℝ) :
    0 < witness90026.lowerEnergy α (1/8) ∧ 0 < witness90026.upperEnergy α (1/8) :=
  packed_energies_pos_of_first_cell (d:=witness90026) (by decide) witness90026_admissible α
    (by decide +kernel) (by decide +kernel)

end BandCollapse
