import CertificateFineRows40022To3581

/-! # Arithmetic enclosure at N = 40022 through physical row 4001 -/
set_option autoImplicit false
namespace BandCollapse

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
certify_factor_rows fineRows40022From3582 on witness40022 modulus 40022 shifts 250 250 from 3582 using
  [(32,-558656550578,-558656549885), (24,-136494509213,-136494508532),
   (36,52557161091,52557161814), (28,292012586432,292012587150),
   (26,-20541363323,-20541362575), (40,369591317110,369591317806),
   (30,-166923988272,-166923987544), (36,-48041818463,-48041817790),
   (30,-68588940306,-68588939620), (44,153772884248,153772884956),
   (16,30234417410,30234418148), (24,125822854582,125822855255),
   (54,653238079,653238397)]

theorem fineRows40022Through4001 : ArithmeticRowRange witness40022 250 250 1 4001 194310369566111 194310369760623 :=
  join_precise_rows (start:=1) (n:=3581) fineRows40022Through3581 fineRows40022From3582

/-- Both endpoints include every coprime von Mangoldt row and both shift families. -/
theorem witness40022_arithmetic_fine : witness40022.arithmetic ∈
    Set.Icc (↑((194310369566111:ℚ)/10^15 : ℚ):ℝ) (↑((194310369760623:ℚ)/10^15 : ℚ):ℝ) := by
  rw [packedArithmetic_eq_row_sum (M:=4001) (lp:=250) (lm:=250) (by decide) witness40022_admissible (by
    apply Prod.ext
    · decide +kernel
    · apply Prod.ext <;> decide +kernel)]
  exact fineRows40022Through4001

end BandCollapse
