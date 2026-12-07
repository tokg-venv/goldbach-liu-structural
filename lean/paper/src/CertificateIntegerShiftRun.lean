import CertificateIntegerShift
import CertificateBlockChecker

/-! # Checkpoint certificates for the integer signed-shift computation -/
set_option autoImplicit false
namespace BandCollapse

def IntegerShiftRange (d : SectionSevenData) (bits k unit a b : ℕ) (lo hi : ℤ) : Prop :=
  modelShiftPortion d k ((a:ℝ)/modelBase d bits) ((b:ℝ)/modelBase d bits) ∈
    Set.Icc ((lo:ℝ)/unit) ((hi:ℝ)/unit)

theorem checked_integer_shift_range {d : SectionSevenData} (hN : 0<d.modulus) (valid : d.admissible=true)
    {bits k unit a b R : ℕ} {lower upper : ℤ} (fit : modelWordsFit d bits) (hU : 0<unit)
    (count i j m : ℕ) (hR : 0<R) (test : (integerShiftRun d bits k R unit count a i j m).any
      (fun v => v.1==b && v.2.1==lower && v.2.2==upper)=true) :
    IntegerShiftRange d bits k unit a b lower upper := by
  cases z : integerShiftRun d bits k R unit count a i j m with
  | none => simp [z] at test
  | some v =>
    obtain ⟨⟨e,l⟩,h⟩ := (show (v.1=b ∧ v.2.1=lower) ∧ v.2.2=upper by simpa [z] using test)
    subst b lower upper
    exact integerShiftRun_sound hN valid fit hR hU z

theorem join_integer_shift_ranges {d : SectionSevenData} {bits k unit a b c : ℕ} {l h L H : ℤ}
    (x : IntegerShiftRange d bits k unit a b l h) (y : IntegerShiftRange d bits k unit b c L H) :
    IntegerShiftRange d bits k unit a c (l+L) (h+H) := by
  unfold IntegerShiftRange at x y ⊢
  rw [←modelShiftPortion_add d k _ ((b:ℝ)/modelBase d bits) _]
  simp only [Int.cast_add,add_div]
  exact ⟨add_le_add x.1 y.1,add_le_add x.2 y.2⟩

theorem modelShift_of_integer_range {d : SectionSevenData} {bits k unit a b : ℕ} {lo hi : ℤ}
    (hN : 0<d.modulus) (valid : d.admissible=true) (fit : modelWordsFit d bits)
    (left : (a:ℤ)=modelDyadicWord d.lowerNodes bits 0)
    (right : (b:ℤ)=modelDyadicWord d.lowerNodes bits d.lowerNodes.lastIndex)
    (run : IntegerShiftRange d bits k unit a b lo hi) :
    d.modelShift k ∈ Set.Icc ((lo:ℝ)/unit) ((hi:ℝ)/unit) := by
  have endpoint (i n : ℕ) (eq : (n:ℤ)=modelDyadicWord d.lowerNodes bits i) :
      (d.lowerNodes.val i:ℝ)/d.modulus = (n:ℝ)/modelBase d bits := by
    rw [modelDyadicWord_exact _ fit.1,←eq]
    dsimp [modelBase]
    push_cast
    ring
  rw [modelShift_eq_full_portion hN valid,endpoint _ _ left,endpoint _ _ right]
  exact run

open Lean Elab Command
declare_syntax_cat integerShiftBlock
syntax "(" num "," num "," num "," num "," num "," windowInt "," windowInt ")" : integerShiftBlock

/-- A row supplies the run length, starting cell indices, final physical endpoint
and two outward-rounded integer bounds. All reported coordinates are checked. -/
elab "certify_integer_shift " result:ident " on " data:ident " with " valid:ident
    " shift " k:num " from " first:num " using " "[" blocks:integerShiftBlock,* "]" : command => do
  let number := fun n => Syntax.mkNumLit (toString (n : Nat))
  let readInt (tok : TSyntax `windowInt) : CommandElabM Int := do
    match tok with
    | `(windowInt| - $n:num) => return -(n.getNat:Int)
    | `(windowInt| $n:num) => return n.getNat
    | _ => throwErrorAt tok "expected signed integer"
  let termInt (z : Int) : CommandElabM Term := do
    if z<0 then `(-$(number z.natAbs):num) else `($(number z.natAbs):num)
  let fits := mkIdent (result.getId.appendAfter "_fits")
  elabCommand (← `(private theorem $fits : modelWordsFit $data 96 := by decide +kernel))
  let mut prev : Option (TSyntax `ident) := none
  let mut a := first.getNat
  let mut lower : Int := 0
  let mut upper : Int := 0
  for tok in blocks.getElems do
    let `(integerShiftBlock| ($count:num,$i:num,$j:num,$m:num,$b:num,$l:windowInt,$h:windowInt)) := tok
      | throwErrorAt tok "invalid shift run"
    let L ← readInt l
    let H ← readInt h
    let row := mkIdent (result.getId.appendAfter ("_at_"++toString a))
    elabCommand (← `(private theorem $row : IntegerShiftRange $data 96 $k (10^27) $(number a) $b $(←termInt L) $(←termInt H) :=
      checked_integer_shift_range (by decide) $valid $fits (by decide) $count $i $j $m (R:=2^160) (by decide) (by decide +kernel)))
    a := b.getNat
    lower := lower+L
    upper := upper+H
    if let some earlier := prev then
      let next := mkIdent (result.getId.appendAfter ("_through_"++toString a))
      elabCommand (← `(private theorem $next : IntegerShiftRange $data 96 $k (10^27) $first $b $(←termInt lower) $(←termInt upper) :=
        join_integer_shift_ranges $earlier $row))
      prev := some next
    else prev := some row
  let some last := prev | throwError "empty shift certificate"
  elabCommand (← `(theorem $result : IntegerShiftRange $data 96 $k (10^27) $first $(number a) $(←termInt lower) $(←termInt upper) := $last))

end BandCollapse
