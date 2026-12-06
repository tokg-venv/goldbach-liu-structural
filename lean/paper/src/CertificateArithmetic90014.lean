import CertificateRows90014
import SectionSevenTests

/-! # Bound on the arithmetic component for N = 90014 -/
namespace BandCollapse

theorem witness90014_arithmetic_enclosure :
    witness90014.arithmetic ∈ Set.Icc (↑(((189772003:ℤ):ℚ)/10^9 : ℚ) : ℝ) (↑(((189801148:ℤ):ℚ)/10^9 : ℚ) : ℝ) := by
  apply packedArithmetic_mem_of_sumBound (M := 9000) (lp := 60) (lm := 60)
    (lo := 189772003) (hi := 189801148) (by decide) witness90014_admissible _ sum90014
  apply Prod.ext
  · decide +kernel
  · apply Prod.ext <;> decide +kernel

end BandCollapse
