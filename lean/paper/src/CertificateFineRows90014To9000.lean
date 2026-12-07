import CertificateFineRows90014To8887

/-! # Arithmetic enclosure at N = 90014 through physical row 9000 -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
certify_factor_rows fineRows90014From8888 on witness90014 modulus 90014 shifts 60 60 from 8888 using
  [(46,13251288855,13251288926), (36,-6397444336,-6397444256),
   (31,-1516503070,-1516503031)]

theorem fineRows90014Through9000 : ArithmeticRowRange witness90014 60 60 1 9000 189786571515580 189786571655665 :=
  join_precise_rows (start:=1) (n:=8887) fineRows90014Through8887 fineRows90014From8888

/-- Both endpoints include every coprime von Mangoldt row and both shift families. -/
theorem witness90014_arithmetic_fine : witness90014.arithmetic ∈
    Set.Icc (↑((189786571515580:ℚ)/10^15 : ℚ):ℝ) (↑((189786571655665:ℚ)/10^15 : ℚ):ℝ) := by
  rw [packedArithmetic_eq_row_sum (M:=9000) (lp:=60) (lm:=60) (by decide) witness90014_admissible (by
    apply Prod.ext
    · decide +kernel
    · apply Prod.ext <;> decide +kernel)]
  exact fineRows90014Through9000

end BandCollapse
