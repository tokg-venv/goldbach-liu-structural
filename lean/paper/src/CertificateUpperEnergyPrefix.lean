import CertificateEnergyChecker
import CertificateChunkEnergy

/-! # Extending a checked upper-energy prefix across module boundaries -/
set_option autoImplicit false
namespace BandCollapse
open Lean Elab Command

/-- Check new cells and add their energy to an already verified prefix.
The supplied offset and integer cap must match the preceding theorem. -/
elab "extend_upper_energy " result:ident " on " data:ident " with " grid:ident adm:ident
    " from " prev:ident " at " off:num cap:num " using " "[" entries:energyEntry,* "]" : command => do
  let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let alpha ← `((1 : ℝ) / Real.log (SectionSevenData.modulus $data))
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
      EnergySumBound $data $alpha false 0 $(num (start+count.getNat)) $(num (total+bound.getNat)) :=
        join_energy_sums (d := $data) (α := $alpha) («lower» := false) (start := 0)
          (a := $pos) (b := $count) (l := $(num total)) (r := $bound) $acc $cell))
    start := start+count.getNat
    total := total+bound.getNat
    acc := joined
  elabCommand (← `(theorem $result : EnergySumBound $data $alpha false 0 $(num start) $(num total) := $acc))

end BandCollapse
