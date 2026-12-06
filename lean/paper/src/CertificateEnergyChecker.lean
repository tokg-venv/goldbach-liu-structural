import CertificateDyadicEnergy
import Lean

/-! # Block certificates for finite element energy sums -/
set_option autoImplicit false
namespace BandCollapse
open Lean Elab Command

declare_syntax_cat energyEntry
syntax "(" num "," num ")" : energyEntry

/-- Each integer is the proposed upper sum in units of 2^-48, before
division by 2π and, for the lower window, by the modulus. -/
elab "check_energy_blocks " result:ident " on " data:ident " with " gridProof:ident
    admProof:ident " lower " flag:term " using " "[" entries:energyEntry,* "]" : command => do
  let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let alpha ← `((1:ℝ)/Real.log (SectionSevenData.modulus $data))
  let mut start := 0
  let mut serial := 0
  let mut blocks : Array (Ident × Nat × Nat × Nat) := #[]
  for e in entries.getElems do
    let `(energyEntry| ($count:num,$cap:num)) := e | throwError "invalid energy block"
    if count.getNat == 0 then throwError "empty energy block"
    let name := mkIdent (result.getId.appendAfter ("_c"++toString serial))
    let proof ← match flag with
      | `(false) => `(check_upper_word_sum $gridProof (by decide) $admProof $(num start) $count $cap
          (by decide +kernel) (by decide +kernel))
      | _ => `(check_energy_sum $gridProof (by decide) $admProof $flag $(num start) $count $cap
          (by decide +kernel) (by decide +kernel))
    elabCommand (← `(private theorem $name : EnergySumBound $data $alpha $flag $(num start) $count $cap := $proof))
    blocks := blocks.push (name,start,count.getNat,cap.getNat)
    start := start+count.getNat
    serial := serial+1
  if blocks.isEmpty then throwError "missing energy blocks"
  for _ in [:blocks.size.log2+1] do
    if blocks.size==1 then break
    let mut next := #[]
    for j in [:((blocks.size+1)/2)] do
      let left := blocks[2*j]!
      if 2*j+1 == blocks.size then next := next.push left
      else
        let (l,pos,a,c) := left
        let (r,_,b,d) := blocks[2*j+1]!
        let name := mkIdent (result.getId.appendAfter ("_c"++toString serial))
        elabCommand (← `(private theorem $name : EnergySumBound $data $alpha $flag $(num pos) $(num (a+b)) $(num (c+d)) :=
          join_energy_sums (d := $data) (α := $alpha) (lower := $flag) (start := $(num pos)) (a := $(num a)) (b := $(num b)) (l := $(num c)) (r := $(num d)) $l $r))
        next := next.push (name,pos,a+b,c+d)
        serial := serial+1
    blocks := next
  let (name,pos,len,cap) := blocks[0]!
  elabCommand (← `(theorem $result : EnergySumBound $data $alpha $flag $(num pos) $(num len) $(num cap) := $name))

end BandCollapse
