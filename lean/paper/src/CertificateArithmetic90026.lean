import CertificateRows90026
import SectionSevenTests

/-! # Bound on the arithmetic component for N = 90026 -/
namespace BandCollapse

theorem witness90026_arithmetic_enclosure :
    witness90026.arithmetic ∈ Set.Icc (↑(((166828235:ℤ):ℚ)/10^9 : ℚ) : ℝ) (↑(((166857380:ℤ):ℚ)/10^9 : ℚ) : ℝ) := by
  apply packedArithmetic_mem_of_sumBound (M := 9002) (lp := 60) (lm := 60)
    (lo := 166828235) (hi := 166857380) (by decide) witness90026_admissible _ sum90026
  apply Prod.ext
  · decide +kernel
  · apply Prod.ext <;> decide +kernel

end BandCollapse
