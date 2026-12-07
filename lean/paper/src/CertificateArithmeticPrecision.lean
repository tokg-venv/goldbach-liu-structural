import CertificateArithmeticFactors

/-! # Precision-controlled bounds on the original archived arithmetic sum -/

set_option autoImplicit false
namespace BandCollapse

/-- An enclosure of consecutive physical rows, in units of 10⁻¹⁵. -/
def ArithmeticRowRange (d : SectionSevenData) (lp lm start count : ℕ) (lo hi : ℤ) : Prop :=
  (∑ i ∈ Finset.range count, coprimeRow d (start+i) lp lm) ∈
    Set.Icc (((lo:ℚ)/10^15:ℚ):ℝ) (((hi:ℚ)/10^15:ℚ):ℝ)

theorem checked_factor_rows {d : SectionSevenData} (hN : 0<d.modulus) {lp lm start count : ℕ}
    (rows : List (ℕ × ℕ)) (hlen : rows.length=count) (lo hi : ℤ)
    (test : (factorBlock d lp lm start rows).any
      (fun v => decide ((lo:ℚ)/10^15≤v.1 ∧ v.2≤(hi:ℚ)/10^15))=true) :
    ArithmeticRowRange d lp lm start count lo hi := by
  subst count
  cases h : factorBlock d lp lm start rows with
  | none => simp [h] at test
  | some v =>
    have bounds : (lo:ℚ)/10^15≤v.1 ∧ v.2≤(hi:ℚ)/10^15 := by simpa [h] using test
    have row := factorBlock_sound hN h
    exact ⟨(Rat.cast_le.mpr bounds.1).trans row.1,row.2.trans (Rat.cast_le.mpr bounds.2)⟩

theorem join_precise_rows {d : SectionSevenData} {lp lm start n m : ℕ} {l r L R : ℤ}
    (a : ArithmeticRowRange d lp lm start n l r) (b : ArithmeticRowRange d lp lm (start+n) m L R) :
    ArithmeticRowRange d lp lm start (n+m) (l+L) (r+R) := by
  simpa only [ArithmeticRowRange,Int.cast_add,add_div] using
    join_arithmetic_blocks d lp lm start n m a b

/-- The truncation dictated by the archived window endpoints identifies the
normalized arithmetic term with the complete finite sum of physical rows. -/
theorem packedArithmetic_eq_row_sum {d : SectionSevenData} {M lp lm : ℕ}
    (hN : 0<d.modulus) (valid : d.admissible=true) (lim : windowShiftLimits d=(M,lp,lm)) :
    d.arithmetic = ∑ i ∈ Finset.range M, coprimeRow d (1+i) lp lm := by
  have floor_cast (q : ℚ) : ⌊(q:ℝ)⌋₊=⌊q⌋₊ :=
    Nat.floor_congr fun n => by exact_mod_cast (Iff.rfl : (n:ℚ)≤q ↔ _)
  have ceil_cast (q : ℚ) : ⌈(q:ℝ)⌉₊=⌈q⌉₊ :=
    Nat.ceil_congr fun n => by exact_mod_cast (Iff.rfl : q≤(n:ℚ) ↔ _)
  have hn : (d.modulus:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj (show (_,_,_)=_ from lim)).imp_right Prod.mk.inj
  unfold SectionSevenData.arithmetic
  dsimp only
  have neg (a b : ℚ) : ⌈(a:ℝ)-(b:ℝ)/d.modulus⌉₊=⌈a-b/d.modulus⌉₊ := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast] using ceil_cast (a-b/d.modulus)
  have plus (a b : ℚ) : ⌈(a:ℝ)/d.modulus+b⌉₊=⌈a/d.modulus+b⌉₊ := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast] using ceil_cast (a/d.modulus+b)
  rw [div_mul_cancel₀ _ hn,floor_cast,neg,plus]
  exact packed_lambdaSum_eq_range d _ _ _ hN valid

open Lean Elab Command

private def factorExponent (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | fuel+1,n => if n%p=0 then factorExponent p fuel (n/p)+1 else 0

private def factorCode (n : ℕ) : ℕ := Id.run do
  if n≤1 then return 0
  let p := n.minFac
  if p=n then return 0
  return 32*p+factorExponent p n.log2 n

private def packedFactors (m N length : ℕ) (plus : Bool) : ℕ := Id.run do
  let mut bits := 0
  for j in [:length] do
    let n := if plus then m+(j+1)*N else (j+1)*N-m
    bits := bits + (factorCode n <<< (17*j))
  return bits

declare_syntax_cat preciseRowBlock
syntax "(" num "," windowInt "," windowInt ")" : preciseRowBlock

/-- Factor discovery runs at elaboration time. Ordinary kernel proofs validate the
prime powers, the omitted zero entries, both shift sums and every claimed endpoint. -/
elab "certify_factor_rows " result:ident " on " data:ident " modulus " N:num
    " shifts " lp:num lm:num " from " start:num " using " "[" entries:preciseRowBlock,* "]" : command => do
  let natTerm := fun n => Syntax.mkNumLit (toString (n : Nat))
  let intValue (tok : TSyntax `windowInt) : CommandElabM Int := do
    match tok with
    | `(windowInt| - $n:num) => return -(n.getNat:Int)
    | `(windowInt| $n:num) => return n.getNat
    | _ => throwErrorAt tok "expected an integer endpoint"
  let intTerm (z : Int) : CommandElabM Term := do
    if z<0 then `(-$(natTerm z.natAbs):num) else `($(natTerm z.natAbs):num)
  let mut first := start.getNat
  let mut previous : Option (TSyntax `ident) := none
  let mut totalLo : Int := 0
  let mut totalHi : Int := 0
  for tok in entries.getElems do
    let `(preciseRowBlock| ($width:num,$l:windowInt,$r:windowInt)) := tok
      | throwErrorAt tok "expected a row block and both endpoints"
    let mut rows : Array Term := #[]
    for j in [:width.getNat] do
      let m := first+j
      let p := m.minFac
      let active := m>1 && m.gcd N.getNat==1 && p^(factorExponent p m.log2 m)==m
      let a := if active then packedFactors m N.getNat lp.getNat true else 0
      let b := if active then packedFactors m N.getNat lm.getNat false else 0
      rows := rows.push (← `(($(natTerm a):num,$(natTerm b):num)))
    let lo ← intValue l
    let hi ← intValue r
    let block := mkIdent (result.getId.appendAfter ("_from_"++toString first))
    let pos := natTerm first
    elabCommand (← `(private theorem $block : ArithmeticRowRange $data $lp $lm $pos $width $(←intTerm lo) $(←intTerm hi) :=
      checked_factor_rows (by decide) [$[$rows],*] (by decide) _ _ (by decide +kernel)))
    first := first+width.getNat
    totalLo := totalLo+lo
    totalHi := totalHi+hi
    if let some prev := previous then
      let next := mkIdent (result.getId.appendAfter ("_to_"++toString first))
      elabCommand (← `(private theorem $next : ArithmeticRowRange $data $lp $lm $start $(natTerm (first-start.getNat))
        $(←intTerm totalLo) $(←intTerm totalHi) := join_precise_rows $prev $block))
      previous := some next
    else previous := some block
  let some last := previous | throwError "empty arithmetic certificate"
  elabCommand (← `(theorem $result : ArithmeticRowRange $data $lp $lm $start $(natTerm (first-start.getNat))
    $(←intTerm totalLo) $(←intTerm totalHi) := $last))

end BandCollapse
