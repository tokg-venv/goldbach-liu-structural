import CertificateArithmeticBlocks
import CertificateWitnessBound
import CertificateLog
import CertificateWitness40022
import CertificateWitness90014
import CertificateWitness90026

/-! # The three archived windows are admissible Hardy operator tests -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 16000 in
theorem witness40022_admissible : witness40022.admissible = true := by decide +kernel

theorem witness40022_quotient_le :
    witness40022.quotient (1/Real.log 40022) (1/8) ≤
      sectionSevenOperatorNorm 40022 (by norm_num; linarith [log_40022_enclosure.1]) := by
  exact packed_window_paper_quotient_le _ (N := 40022) rfl (by decide)
    (by norm_num; linarith [log_40022_enclosure.1]) witness40022_admissible

set_option maxRecDepth 16000 in
theorem witness90014_admissible : witness90014.admissible = true := by decide +kernel

theorem witness90014_quotient_le :
    witness90014.quotient (1/Real.log 90014) (1/8) ≤
      sectionSevenOperatorNorm 90014 (by norm_num; linarith [log_90014_enclosure.1]) := by
  exact packed_window_paper_quotient_le _ (N := 90014) rfl (by decide)
    (by norm_num; linarith [log_90014_enclosure.1]) witness90014_admissible

set_option maxRecDepth 16000 in
theorem witness90026_admissible : witness90026.admissible = true := by decide +kernel

theorem witness90026_quotient_le :
    witness90026.quotient (1/Real.log 90026) (1/8) ≤
      sectionSevenOperatorNorm 90026 (by norm_num; linarith [log_90026_enclosure.1]) := by
  exact packed_window_paper_quotient_le _ (N := 90026) rfl (by decide)
    (by norm_num; linarith [log_90026_enclosure.1]) witness90026_admissible

open ArithmeticFunction

set_option maxRecDepth 16000 in
theorem witness40022_positive_shift_atom :
    packedArithmeticAtom witness40022 3 160091 ∈ Set.Icc (215.652607:ℝ) (215.652608) := by
  have h := check_lattice_atom witness40022 3 160091 3 160091 1 17 14 (10^10)
    (215.652607) (215.652608) (by decide) (by decide) (by decide) (by decide)
    (vonMangoldt_apply_prime (by norm_num)) (vonMangoldt_apply_prime (by norm_num)) (by decide +kernel)
  exact h

set_option maxRecDepth 16000 in
theorem witness90014_positive_shift_atom :
    packedArithmeticAtom witness90014 3 90017 ∈ Set.Icc (-535.251537:ℝ) (-535.251536) := by
  have h := check_lattice_atom witness90014 3 90017 3 90017 1 16 14 (10^10)
    (-535.251537) (-535.251536) (by decide) (by decide) (by decide) (by decide)
    (vonMangoldt_apply_prime (by norm_num)) (vonMangoldt_apply_prime (by norm_num)) (by decide +kernel)
  convert h using 1; norm_num

set_option maxRecDepth 16000 in
theorem witness90026_positive_shift_atom :
    packedArithmeticAtom witness90026 3 720211 ∈ Set.Icc (-272.191162:ℝ) (-272.191161) := by
  have h := check_lattice_atom witness90026 3 720211 3 720211 1 19 14 (10^10)
    (-272.191162) (-272.191161) (by decide) (by decide) (by decide) (by decide)
    (vonMangoldt_apply_prime (by norm_num)) (vonMangoldt_apply_prime (by norm_num)) (by decide +kernel)
  convert h using 1; norm_num


set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem witness40022_arithmetic_row_three :
    packedArithmeticRow witness40022 3 250 250 ∈ Set.Icc (0.00866439:ℝ) 0.00866441 := by
  exact_mod_cast check_arithmetic_row witness40022 3 250 250 0.00866439 0.00866441
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem witness90014_arithmetic_row_three :
    packedArithmeticRow witness90014 3 60 60 ∈ Set.Icc (0.00642540:ℝ) 0.00642541 := by
  exact_mod_cast check_arithmetic_row witness90014 3 60 60 0.00642540 0.00642541
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem witness90026_arithmetic_row_three :
    packedArithmeticRow witness90026 3 60 60 ∈ Set.Icc (0.00544687:ℝ) 0.00544688 := by
  exact_mod_cast check_arithmetic_row witness90026 3 60 60 0.00544687 0.00544688
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem witness90014_first32 :
    (∑ k ∈ Finset.range 32, coprimeRow witness90014 (1+k) 60 60) ∈
      Set.Icc (0.02756448:ℝ) 0.02756449 := by
  exact_mod_cast check_arithmetic_block witness90014 (by decide) 60 60 1 32
    0.02756448 0.02756449 (by decide +kernel)

end BandCollapse
