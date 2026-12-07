import CertificateEnergyChecker
import CertificateChunkEnergy

/-! # Extending a checked upper-energy prefix across module boundaries -/
set_option autoImplicit false
namespace BandCollapse
open Lean Elab Command

/-- Check new cells and add their energy to an already verified prefix.
The origin starts an independent range. The previous theorem must
cover the cells from that origin up to the supplied offset. -/
elab "extend_upper_energy " result:ident " on " data:ident " with " grid:ident adm:ident
    " from " prev:ident " at " off:num cap:num " starting_at " base:num " using " "[" entries:energyEntry,* "]" : command => do
  let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let alpha ← `((1 : ℝ) / Real.log (SectionSevenData.modulus $data))
  let origin := base.getNat
  if off.getNat < origin then throwError "energy offset precedes its origin"
  let mut start := off.getNat
  let mut total := cap.getNat
  let mut acc := prev
  for entry in entries.getElems do
    let `(energyEntry| ($count:num,$bound:num)) := entry | throwError "invalid energy block"
    if count.getNat == 0 then throwError "empty energy block"
    let pos := num start
    let cell := mkIdent (result.getId.appendAfter ("_block" ++ toString start))
    elabCommand (← `(private theorem $cell : EnergySumBound $data $alpha false $pos $count $bound :=
      check_upper_mass_on_leaves $grid (by decide) $adm $pos $count $bound (by decide +kernel) (by decide +kernel)))
    let joined := mkIdent (result.getId.appendAfter ("_through" ++ toString (start+count.getNat)))
    elabCommand (← `(private theorem $joined :
      EnergySumBound $data $alpha false $(num origin) $(num (start+count.getNat-origin)) $(num (total+bound.getNat)) :=
        join_energy_sums (d := $data) (α := $alpha) («lower» := false) (start := $(num origin))
          (a := $(num (start-origin))) (b := $count) (l := $(num total)) (r := $bound) $acc $cell))
    start := start+count.getNat
    total := total+bound.getNat
    acc := joined
  elabCommand (← `(theorem $result : EnergySumBound $data $alpha false $(num origin) $(num (start-origin)) $(num total) := $acc))

/-- A prefix is an energy range with origin zero. -/
macro "extend_upper_energy " result:ident " on " data:ident " with " grid:ident adm:ident
    " from " prev:ident " at " off:num cap:num " using " "[" entries:energyEntry,* "]" : command =>
  `(extend_upper_energy $result on $data with $grid $adm from $prev at $off $cap starting_at 0 using [$entries,*])

end BandCollapse
