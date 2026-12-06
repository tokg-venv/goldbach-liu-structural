import CertificateRows40022
import SectionSevenTests

/-! # Bound on the arithmetic component for N = 40022 -/
namespace BandCollapse

theorem witness40022_arithmetic_enclosure :
    witness40022.arithmetic ∈ Set.Icc (↑(((194303032:ℤ):ℚ)/10^9 : ℚ) : ℝ) (↑(((194317705:ℤ):ℚ)/10^9 : ℚ) : ℝ) := by
  apply packedArithmetic_mem_of_sumBound (M := 4001) (lp := 250) (lm := 250)
    (lo := 194303032) (hi := 194317705) (by decide) witness40022_admissible _ sum40022
  apply Prod.ext
  · decide +kernel
  · apply Prod.ext <;> decide +kernel

end BandCollapse
