import CertificateArithmeticBlocks
import Lean

/-! # Reflection of block bounds for the exact lattice sum -/
set_option autoImplicit false
namespace BandCollapse
open Lean Elab Command

/-- Integers encode endpoints in units of one billionth. -/
def WindowSumBound (d : SectionSevenData) (lp lm start count : ℕ) (lo hi : ℤ) : Prop :=
  (∑ k ∈ Finset.range count, coprimeRow d (start+k) lp lm) ∈
    Set.Icc (((lo:ℚ)/10^9:ℚ):ℝ) (((hi:ℚ)/10^9:ℚ):ℝ)

theorem windowSumBound_of_check (d : SectionSevenData) (hn : 0<d.modulus) (lp lm start count : ℕ)
    (a b : ℤ) (h : (certifyBlock d lp lm start count).any (fun v =>
      decide ((a:ℚ)/10^9 ≤ v.1 ∧ v.2 ≤ (b:ℚ)/10^9))=true) :
    WindowSumBound d lp lm start count a b :=
  check_arithmetic_block d hn lp lm start count _ _ h

theorem windowSumBound_join {d : SectionSevenData} {lp lm start l r : ℕ} {a b c e : ℤ}
    (h₁ : WindowSumBound d lp lm start l a b) (h₂ : WindowSumBound d lp lm (start+l) r c e) :
    WindowSumBound d lp lm start (l+r) (a+c) (b+e) := by
  have h := join_arithmetic_blocks d lp lm start l r h₁ h₂
  simpa only [WindowSumBound,Int.cast_add,add_div] using h

/-- Truncation parameters on the stored rational nodes. -/
def windowShiftLimits (d : SectionSevenData) : ℕ × ℕ × ℕ :=
  let f := d.lowerNodes
  let g := d.upperNodes
  (⌊f.val f.lastIndex⌋₊,⌈g.val g.lastIndex-f.val 0/d.modulus⌉₊-1,
    ⌈f.val f.lastIndex/d.modulus+g.val g.lastIndex⌉₊-1)

/-- The arithmetic component in the physical-grid Hardy quotient. -/
noncomputable def SectionSevenData.arithmetic (d : SectionSevenData) : ℝ :=
  let af := (d.lowerNodes.val 0:ℝ)/d.modulus
  let bf := (d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus
  let bg : ℝ := d.upperNodes.val d.upperNodes.lastIndex
  lambdaSum d.modulus ⌊bf*d.modulus⌋₊ (⌈bg-af⌉₊-1) (⌈bf+bg⌉₊-1)
    (fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u))
    (fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u)

theorem packedArithmetic_mem_of_sumBound {d : SectionSevenData} {M lp lm : ℕ} {lo hi : ℤ}
    (hN : 0<d.modulus) (valid : d.admissible=true) (lim : windowShiftLimits d=(M,lp,lm))
    (bound : WindowSumBound d lp lm 1 M lo hi) :
    d.arithmetic ∈ Set.Icc (((lo:ℚ)/10^9:ℚ):ℝ) (((hi:ℚ)/10^9:ℚ):ℝ) := by
  have floor_cast (q : ℚ) : ⌊(q:ℝ)⌋₊=⌊q⌋₊ :=
    Nat.floor_congr fun n => by exact_mod_cast (Iff.rfl : (n:ℚ)≤q ↔ _)
  have ceil_cast (q : ℚ) : ⌈(q:ℝ)⌉₊=⌈q⌉₊ :=
    Nat.ceil_congr fun n => by exact_mod_cast (Iff.rfl : q≤(n:ℚ) ↔ _)
  have hn : (d.modulus:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold windowShiftLimits at lim
  dsimp only at lim
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj lim |>.imp_right Prod.mk.inj
  unfold SectionSevenData.arithmetic
  dsimp only
  have neg (a b : ℚ) : ⌈(a:ℝ)-(b:ℝ)/d.modulus⌉₊=⌈a-b/d.modulus⌉₊ := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast] using ceil_cast (a-b/d.modulus)
  have plus (a b : ℚ) : ⌈(a:ℝ)/d.modulus+(b:ℝ)⌉₊=⌈a/d.modulus+b⌉₊ := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast] using ceil_cast (a/d.modulus+b)
  rw [div_mul_cancel₀ _ hn,floor_cast,neg,plus]
  rw [packed_lambdaSum_eq_range d _ _ _ hN valid]
  exact bound

declare_syntax_cat windowInt
syntax num : windowInt
syntax "-" num : windowInt
declare_syntax_cat windowEntry
syntax "(" num "," windowInt ")" : windowEntry

/-- Independently check each block in the kernel, bind its proof as a
theorem, and assemble a balanced tree of consecutive sums. The supplied
integer is a proposed lower-endpoint anchor, checked with a margin of 100
units below and 101 above. -/
elab "check_window_blocks " result:ident " on " data:ident " shifts " lp:num lm:num
    " from " start:num " using " "[" entries:windowEntry,* "]" : command => do
  let mut first := start.getNat
  let mut serial := 0
  let mut items : Array (Ident × Nat × Nat × Int × Int) := #[]
  let termNat := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let termInt := fun (i : Int) => do
    if i < 0 then `(- $(termNat i.natAbs):num) else `($(termNat i.natAbs):num)
  for entry in entries.getElems do
    let `(windowEntry| ($width:num,$signed:windowInt)) := entry | throwError "invalid block"
    if width.getNat=0 then throwError "zero-width block"
    let center : Int ← match signed with
      | `(windowInt| - $n:num) => pure (-(n.getNat:Int))
      | `(windowInt| $n:num) => pure n.getNat
      | _ => throwError "invalid signed anchor"
    let lo := center-100
    let hi := center+101
    let name := mkIdent (result.getId.appendAfter ("_b"++toString serial))
    let a ← termInt lo
    let b ← termInt hi
    let pos := termNat first
    elabCommand (← `(private theorem $name : WindowSumBound $data $lp $lm $pos $width $a $b :=
      windowSumBound_of_check $data (by decide) $lp $lm $pos $width $a $b (by decide +kernel)))
    items := items.push (name,first,width.getNat,lo,hi)
    first := first+width.getNat
    serial := serial+1
  if items.isEmpty then throwError "empty interval certificate"
  for _ in [:items.size.log2+1] do
    if items.size=1 then break
    let mut next := #[]
    for j in [:((items.size+1)/2)] do
      let left := items[2*j]!
      if 2*j+1 == items.size then
        next := next.push left
      else
        let (n₁,pos,len,a,b) := left
        let (n₂,_,right,c,e) := items[2*j+1]!
        let name := mkIdent (result.getId.appendAfter ("_b"++toString serial))
        let lo ← termInt (a+c)
        let hi ← termInt (b+e)
        elabCommand (← `(private theorem $name : WindowSumBound $data $lp $lm $(termNat pos) $(termNat (len+right)) $lo $hi :=
          windowSumBound_join $n₁ $n₂))
        next := next.push (name,pos,len+right,a+c,b+e)
        serial := serial+1
    items := next
  let (name,pos,len,a,b) := items[0]!
  elabCommand (← `(theorem $result : WindowSumBound $data $lp $lm $(termNat pos) $(termNat len) $(← termInt a) $(← termInt b) := $name))
end BandCollapse
