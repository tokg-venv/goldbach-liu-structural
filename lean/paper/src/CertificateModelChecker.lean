import CertificateModelBounds
import Lean

/-! # Assemble certified shift integrals in the Section 7 model sum -/
set_option autoImplicit false
namespace BandCollapse
open Lean Elab Command

/-- The list gives one signed cap per positive shift, in units of 2^-48
before multiplication by the common factor 2 C₂. -/
elab "check_model_shifts " result:ident " on " data:ident " with " adm:ident
    " parts " parts:num " caps " "[" caps:windowInt,* "]" : command => do
  let number := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let signed := fun (z : Int) => do
    if z < 0 then `(- $(number z.natAbs):num) else `($(number z.natAbs):num)
  let mut index := 1
  let mut blocks : Array (Ident × Nat × Nat × Int) := #[]
  for cap in caps.getElems do
    let capValue : Int ← match cap with
      | `(windowInt| - $n:num) => pure (-(n.getNat:Int))
      | `(windowInt| $n:num) => pure n.getNat
      | _ => throwError "expected a signed integer"
    let capTerm ← signed capValue
    let name := mkIdent (result.getId.appendAfter ("_shift"++toString index))
    elabCommand (← `(private theorem $name : ModelBlockBound $data $(number index) 1 $capTerm :=
      check_model_shift (by decide) $adm $parts $(number index) (by decide) $capTerm (by decide +kernel)))
    blocks := blocks.push (name,index,1,capValue)
    index := index+1
  if blocks.isEmpty then throwError "missing shift bounds"
  for _ in [:blocks.size.log2+1] do
    if blocks.size==1 then break
    let mut next := #[]
    for j in [:((blocks.size+1)/2)] do
      let left := blocks[2*j]!
      if 2*j+1 == blocks.size then next := next.push left
      else
        let (l,k,a,c) := left
        let (r,_,b,d) := blocks[2*j+1]!
        let name := mkIdent (result.getId.appendAfter ("_group"++toString index))
        elabCommand (← `(private theorem $name : ModelBlockBound $data $(number k) $(number (a+b)) $(← signed (c+d)) :=
          join_model_blocks (d:=$data) (start:=$(number k)) (a:=$(number a)) (b:=$(number b))
            (l:=$(← signed c)) (r:=$(← signed d)) $l $r))
        index := index+1
        next := next.push (name,k,a+b,c+d)
    blocks := next
  let (name,k,count,cap) := blocks[0]!
  elabCommand (← `(theorem $result : ModelBlockBound $data $(number k) $(number count) $(← signed cap) := $name))

end BandCollapse
