import Lean
import Mathlib.Data.Rat.Cast.Defs

/-! # Exact dyadic input for the Section 7 certificate windows

A block stores little-endian fixed-width words as a natural number. The
elaborator embeds ordinary constructors and numerals; subsequent proofs
compute on these constants in the kernel. -/
set_option autoImplicit false
namespace BandCollapse

inductive SampleTree where
  | leaf (count packed : ℕ)
  | progression (count start step residueBits residues : ℕ)
  | branch (splitAt : ℕ) (left right : SampleTree)
deriving Inhabited

namespace SampleTree

def count : SampleTree → ℕ
  | .leaf n _ | .progression n .. => n
  | .branch k _ r => k+r.count

def word (bits i : ℕ) : SampleTree → ℕ
  | .leaf _ packed => (packed >>> (bits*i)) % (2^bits)
  | .progression _ start step bits residues =>
    start+i*step+((residues >>> (bits*i)) % (2^bits)) % step
  | .branch k l r => if i<k then l.word bits i else r.word bits (i-k)

end SampleTree

structure SampleVector where
  bits : ℕ
  fractionalBits : ℕ
  data : SampleTree
deriving Inhabited

def SampleVector.numerator (v : SampleVector) (i : ℕ) : ℤ :=
  (v.data.word v.bits i : ℤ) - (2:ℤ)^(v.bits-1)

def SampleVector.val (v : SampleVector) (i : ℕ) : ℚ :=
  (v.numerator i : ℚ)/2^v.fractionalBits

structure SectionSevenData where
  modulus : ℕ
  lowerNodes : SampleVector
  lowerValues : SampleVector
  upperNodes : SampleVector
  upperValues : SampleVector
deriving Inhabited

open Lean Elab Term

private def littleEndian (data : ByteArray) (start len : ℕ) : ℕ := Id.run do
  let mut acc := 0
  for j in [:len] do
    acc := (acc <<< 8) + data[start+len-1-j]!.toNat
  return acc

/-- A nearly uniform run has the form start+i*step+r_i with
0≤r_i<step. This gives an order proof independent of the number of nodes.
The values are the exact source integers, including the rounding at each knot. -/
private def coordinateBlocks (bytes : ByteArray) (start width size : ℕ) : TermElabM (Array (ℕ × Expr)) := do
  let readWord := fun i => littleEndian bytes (start+width*i) width
  let mut nodes := #[]
  let mut i := 0
  for _ in [:size] do
    if i == size then break
    let first := readWord i
    let mut last := first
    let mut n := 1
    let mut step := 1
    for j in [1:min 1024 (size-i)] do
      let w := readWord (i+j)
      if w ≤ last then throwError "non-increasing coordinate vector"
      let candidate := if j == 1 then w-last else min step (w-last)
      if w-first-j*candidate ≥ candidate then break
      last := w
      step := candidate
      n := j+1
    let bits := (last-first-(n-1)*step).log2+1
    let mut payload := 0
    for j in [:n] do
      let idx := n-1-j
      let w := readWord (i+idx)
      let base := first+idx*step
      let r := w-base
      if w < base || r ≥ step || r ≥ 2^bits then throwError "invalid coordinate residual"
      payload := (payload <<< bits)+r
    let term := mkAppN (mkConst ``SampleTree.progression)
      #[mkRawNatLit n,mkRawNatLit first,mkRawNatLit step,mkRawNatLit bits,mkRawNatLit payload]
    nodes := nodes.push (n,term)
    i := i+n
  return nodes

private def vectorLiteral (bytes : ByteArray) (start size : ℕ) (coordinates : Bool) : TermElabM (Expr × ℕ) := do
  if start+2 > bytes.size then throwError "truncated array header"
  let width := bytes[start]!.toNat
  let frac := bytes[start+1]!.toNat
  if width == 0 || width > 16 || frac > 96 then throwError "invalid dyadic word format"
  let stop := start+2+width*size
  if stop > bytes.size then throwError "truncated array payload"
  let mut nodes : Array (ℕ × Expr) := #[]
  if coordinates then nodes ← coordinateBlocks bytes (start+2) width size
  else
    for b in [:((size+63)/64)] do
      let n := min 64 (size-64*b)
      let w := littleEndian bytes (start+2+64*b*width) (n*width)
      nodes := nodes.push (n,mkApp2 (mkConst ``SampleTree.leaf) (mkRawNatLit n) (mkRawNatLit w))
  for _ in [:nodes.size.log2+1] do
    if nodes.size == 1 then break
    let mut next := #[]
    for i in [:((nodes.size+1)/2)] do
      let (n,l) := nodes[2*i]!
      if 2*i+1 < nodes.size then
        let (m,r) := nodes[2*i+1]!
        next := next.push (n+m,mkApp3 (mkConst ``SampleTree.branch) (mkRawNatLit n) l r)
      else next := next.push (n,l)
    nodes := next
  let term := mkApp3 (mkConst ``SampleVector.mk) (mkRawNatLit (8*width)) (mkRawNatLit frac) nodes[0]!.2
  return (term,stop)

/-- Read the immutable integer window file relative to the Lean module. -/
elab "section_seven_data " path:str : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (dir / path.getString)
  if bytes.size < 32 || bytes.extract 0 8 != "GBNODES1".toUTF8 then throwError "invalid window header"
  let n := littleEndian bytes 8 8
  let nf := littleEndian bytes 16 8
  let ng := littleEndian bytes 24 8
  if nf < 2 || ng < 2 then throwError "expected at least two nodes per mesh"
  let (xf,p) ← vectorLiteral bytes 32 nf true
  let (vf,p) ← vectorLiteral bytes p nf false
  let (xg,p) ← vectorLiteral bytes p ng true
  let (vg,p) ← vectorLiteral bytes p ng false
  if p != bytes.size then throwError "trailing window data"
  return mkAppN (mkConst ``SectionSevenData.mk) #[mkRawNatLit n,xf,vf,xg,vg]

end BandCollapse
