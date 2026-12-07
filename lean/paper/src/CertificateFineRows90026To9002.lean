import CertificateFineRows90026To8887

/-! # Arithmetic enclosure at N = 90026 through physical row 9002 -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
certify_factor_rows fineRows90026From8888 on witness90026 modulus 90026 shifts 60 60 from 8888 using
  [(46,-7277070705,-7277070625), (36,-2228109817,-2228109743),
   (33,-2733944134,-2733944086)]

theorem fineRows90026Through9002 : ArithmeticRowRange witness90026 60 60 1 9002 166842812886321 166842812970535 :=
  join_precise_rows (start:=1) (n:=8887) fineRows90026Through8887 fineRows90026From8888

/-- Both endpoints include every coprime von Mangoldt row and both shift families. -/
theorem witness90026_arithmetic_fine : witness90026.arithmetic ∈
    Set.Icc (↑((166842812886321:ℚ)/10^15 : ℚ):ℝ) (↑((166842812970535:ℚ)/10^15 : ℚ):ℝ) := by
  rw [packedArithmetic_eq_row_sum (M:=9002) (lp:=60) (lm:=60) (by decide) witness90026_admissible (by
    apply Prod.ext
    · decide +kernel
    · apply Prod.ext <;> decide +kernel)]
  exact fineRows90026Through9002

end BandCollapse
