import CertificateModelEntries
import Lean

/-! # Small independent kernel checks for rectangles of a single shift -/
set_option autoImplicit false
namespace BandCollapse

/-- The signed mass in consecutive cells of the original quadrature mesh. -/
def modelSliceCap (d : SectionSevenData) (parts k start : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | j+1 => do
    let prev ← modelSliceCap d parts k start j
    let a := modelCut d parts (start+j)
    let b := modelCut d parts (start+j+1)
    let v ← modelIntegrandBand d k a b
    return prev+⌈(b-a)*v.2*2^48⌉

/-- Joining a previously checked prefix and a slice preserves the exact
signed cap and every original cell endpoint, including rounding at each cell. -/
theorem join_model_slice {d : SectionSevenData} {parts k start count : ℕ} {l r : ℤ}
    (init : modelShiftCap d parts k start = some l) (slice : modelSliceCap d parts k start count = some r) :
    modelShiftCap d parts k (start+count) = some (l+r) := by
  induction count generalizing r with
  | zero =>
    simp [modelSliceCap] at slice
    simpa [← slice] using init
  | succ j ih =>
    cases prev : modelSliceCap d parts k start j with
    | none => simp [modelSliceCap,prev] at slice
    | some v =>
      have first := ih prev
      cases rect : modelIntegrandBand d k (modelCut d parts (start+j)) (modelCut d parts (start+j+1)) with
      | none => simp [modelSliceCap,prev,rect] at slice
      | some band =>
        simp [modelSliceCap,prev,rect] at slice
        change modelShiftCap d parts k ((start+j)+1) = some (l+r)
        rw [modelShiftCap,first]
        simp [rect,← slice,Int.add_assoc]

private theorem join_slice_at {d : SectionSevenData} {parts k start count stop : ℕ} {l r total : ℤ}
    (positions : start+count=stop) (masses : l+r=total)
    (init : modelShiftCap d parts k start = some l) (slice : modelSliceCap d parts k start count = some r) :
    modelShiftCap d parts k stop = some total := by
  simpa only [positions,masses] using join_model_slice init slice

private theorem join_shifts_at {d : SectionSevenData} {count : ℕ} {l r total : ℤ}
    (masses : l+r=total) (init : ModelBlockBound d 1 count l) (shiftBound : ModelBlockBound d (count+1) 1 r) :
    ModelBlockBound d 1 (count+1) total := by
  rw [← masses]
  exact join_model_blocks init (by simpa only [Nat.one_add] using shiftBound)

/-- Assemble a shift after its exact rectangle sum has been verified. -/
theorem check_model_shift_from_slices {d : SectionSevenData} (hn : 0<d.modulus) (valid : d.admissible=true)
    {parts k : ℕ} (hp : 0<parts) {sum cap : ℤ}
    (checked : modelShiftCap d parts k parts = some sum) (rounding : ⌈modelFactor (k*d.modulus) * sum⌉ ≤ cap) :
    ModelBlockBound d k 1 cap := by
  apply check_model_shift hn valid parts k hp cap
  simp [modelContributionCap,checked,rounding]

open Lean Elab Command

private def number (n : Nat) : NumLit := Syntax.mkNumLit (toString n)

private def signed (z : Int) : CommandElabM Term := do
  if z < 0 then `(- $(number z.natAbs):num) else `($(number z.natAbs):num)

private def readCap (s : TSyntax `windowInt) : CommandElabM Int := do
  match s with
  | `(windowInt| - $n:num) => pure (-(n.getNat : Int))
  | `(windowInt| $n:num) => pure (n.getNat : Int)
  | _ => throwError "expected a signed integer"

/-- Check one shift in blocks of a fixed size. The final block ends exactly
at the last grid cell. Each signed entry is recomputed by the kernel. -/
elab "check_model_rectangles " result:ident " on " data:ident " with " adm:ident
    " shift " k:num " parts " parts:num " block " size:num " cap " target:windowInt
    " using " "[" entries:windowInt,* "]" : command => do
  if size.getNat == 0 || parts.getNat == 0 then throwError "missing quadrature cells"
  let mut acc := mkIdent (result.getId.appendAfter "_empty")
  elabCommand (← `(private theorem $acc : modelShiftCap $data $parts $k 0 = some 0 := rfl))
  let mut pos := 0
  let mut total : Int := 0
  for entry in entries.getElems do
    let count := min size.getNat (parts.getNat-pos)
    if count == 0 then throwError "too many rectangle sums"
    let amount ← readCap entry
    let next := mkIdent (result.getId.appendAfter ("_to"++toString (pos+count)))
    elabCommand (← `(private theorem $next :
        modelShiftCap $data $parts $k $(number (pos+count)) = some $(← signed (total+amount)) :=
      join_slice_at (start:=$(number pos)) (count:=$(number count))
        (l:=$(← signed total)) (r:=$(← signed amount)) (by decide) (by decide) $acc (by decide +kernel)))
    acc := next
    total := total+amount
    pos := pos+count
  if pos != parts.getNat then throwError "missing rectangle sums"
  elabCommand (← `(private theorem $result : ModelBlockBound $data $k 1 $(← signed (← readCap target)) :=
    check_model_shift_from_slices (by decide) $adm (by decide) $acc (by decide +kernel)))

declare_syntax_cat modelSliceEntry
syntax "(" num "," windowInt "," "[" windowInt,* "]" ")" : modelSliceEntry

/-- Extend a consecutive sum of model shifts. A short shift can be checked
directly. For longer shifts the entries certify successive rectangle blocks. -/
elab "extend_model_sum " result:ident " on " data:ident " with " adm:ident
    " after " prev:ident " through " last:num " total " old:windowInt " block " size:num
    " using " "[" entries:modelSliceEntry,* "]" : command => do
  let mut acc := prev
  let mut count := last.getNat
  let mut total ← readCap old
  for entry in entries.getElems do
    let `(modelSliceEntry| ($mesh:num, $limitTerm:windowInt, [$masses:windowInt,*])) := entry
      | throwError "invalid shift entry"
    let amount ← readCap limitTerm
    let k := number (count+1)
    let rowName := mkIdent (result.getId.appendAfter ("_shift"++toString (count+1)))
    if masses.getElems.isEmpty then
      if mesh.getNat > size.getNat then throwError "missing rectangle sums for a long shift"
      elabCommand (← `(private theorem $rowName : ModelBlockBound $data $k 1 $(← signed amount) :=
        checked_model_entries $data (by decide) $adm $k [($mesh,$(← signed amount))] (by decide +kernel)))
    else
      elabCommand (← `(check_model_rectangles $rowName on $data with $adm shift $k parts $mesh
        block $size cap $limitTerm using [$masses,*]))
    let next := mkIdent (result.getId.appendAfter ("_through"++toString (count+1)))
    elabCommand (← `(private theorem $next : ModelBlockBound $data 1 $k $(← signed (total+amount)) :=
      join_shifts_at (count:=$(number count)) (l:=$(← signed total)) (r:=$(← signed amount))
        (by decide) $acc $rowName))
    acc := next
    count := count+1
    total := total+amount
  elabCommand (← `(theorem $result : ModelBlockBound $data 1 $(number count) $(← signed total) := $acc))

end BandCollapse
