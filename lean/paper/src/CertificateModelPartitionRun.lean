import CertificateModelPartition
import CertificateBlockChecker

/-! # Kernel checking blocks of one two-sided shift certificate -/
set_option autoImplicit false
namespace BandCollapse

/-- Units of the two integer endpoints in the archived model certificates. -/
private abbrev modelUnit : ℕ := 10^24

/-- Cumulative enclosure from the first archived lower node (in u). -/
def ModelPrefixBound (d : SectionSevenData) (k : ℕ) (b : ℚ) (lo hi : ℤ) : Prop :=
  modelShiftPortion d k ((d.lowerNodes.val 0:ℝ)/d.modulus) b ∈
    Set.Icc ((lo:ℝ)/(modelUnit:ℝ)) ((hi:ℝ)/(modelUnit:ℝ))

theorem empty_model_prefix (d : SectionSevenData) (k : ℕ) {a : ℚ}
    (ha : d.lowerNodes.val 0/d.modulus = a) : ModelPrefixBound d k a 0 0 := by
  unfold ModelPrefixBound
  rw [← ha, Rat.cast_div, Rat.cast_natCast]
  simp [modelShiftPortion]

private theorem extend_model_prefix {d : SectionSevenData} (valid : d.admissible=true)
    {k count i j m : ℕ} {a b : ℚ} {l h p q L H : ℤ}
    (lower : l+p=L) (upper : h+q=H) (prev : ModelPrefixBound d k a l h)
    (check : (modelPartitionBand d k (2^128) modelUnit a b (modelKnotRun d k count i j m)).any
      (fun z => z.1 == p && z.2 == q) = true) : ModelPrefixBound d k b L H := by
  obtain rfl := lower
  obtain rfl := upper
  have row := check_model_partition valid (by decide : 0<2^128) (by decide : 0 < modelUnit) p q check
  unfold ModelPrefixBound at prev ⊢
  rw [← modelShiftPortion_add d k _ a b]
  simp only [Int.cast_add,add_div]
  exact ⟨add_le_add prev.1 row.1,add_le_add prev.2 row.2⟩

/-- At the last archived lower knot the cumulative enclosure is an
enclosure of the whole shift (over the real line). -/
theorem modelShift_of_full_prefix {d : SectionSevenData} (hn : 0<d.modulus)
    (valid : d.admissible=true) {k : ℕ} {b : ℚ} {l h : ℤ} (endKnot : d.lowerNodes.val d.lowerNodes.lastIndex/d.modulus=b)
    (total : ModelPrefixBound d k b l h) :
    d.modelShift k ∈ Set.Icc ((l:ℝ)/(modelUnit:ℝ)) ((h:ℝ)/(modelUnit:ℝ)) := by
  rw [modelShift_eq_full_portion hn valid]
  unfold ModelPrefixBound at total
  simpa only [←endKnot,Rat.cast_div,Rat.cast_natCast] using total

open Lean Elab Command

declare_syntax_cat signedMeshBlock
syntax "(" num "," num "," num "," num "," num "/" num "," windowInt "," windowInt ")" : signedMeshBlock

private def intTerm (v : Int) : CommandElabM Term := do
  let n := Syntax.mkNumLit (toString v.natAbs)
  if v < 0 then `(- $n:num) else `($n:num)

private def intValue (s : TSyntax `windowInt) : CommandElabM Int := do
  match s with
  | `(windowInt| - $n:num) => pure (-(n.getNat : Int))
  | `(windowInt| $n:num) => pure (n.getNat : Int)
  | _ => throwError "expected signed integer"

/-- Validate blocks against the archived tables. Each record supplies the
number of cells, the initial lower/upper/upper indices, its right endpoint
in u, and the two integer endpoints of the outward-rounded block sum. -/
elab "certify_signed_shift " result:ident " on " data:ident " with " adm:ident
    " shift " k:num " from " init:ident " at " startN:num "/" startD:num
    " totals " oldL:windowInt oldH:windowInt " using " "[" blocks:signedMeshBlock,* "]" : command => do
  let mut prev := init
  let mut a : Term ← `(($startN / $startD : ℚ))
  let mut lo ← intValue oldL
  let mut hi ← intValue oldH
  for row in blocks.getElems do
    let `(signedMeshBlock| ($count:num,$i:num,$j:num,$m:num,$bn:num / $bd:num,$low:windowInt,$high:windowInt)) := row
      | throwErrorAt row "invalid model partition block"
    let p ← intValue low
    let q ← intValue high
    let b : Term ← `(($bn / $bd : ℚ))
    let next := mkIdent (result.getId.appendAfter ("_at_" ++ toString bn.getNat ++ "_" ++ toString bd.getNat))
    elabCommand (← `(private theorem $next : ModelPrefixBound $data $k $b $(← intTerm (lo+p)) $(← intTerm (hi+q)) :=
      extend_model_prefix $adm (a:=$a) (count:=$count) (i:=$i) (j:=$j) (m:=$m)
        (l:=$(← intTerm lo)) (h:=$(← intTerm hi)) (p:=$(← intTerm p)) (q:=$(← intTerm q))
        (by decide) (by decide) $prev (by decide +kernel)))
    prev := next
    a := b
    lo := lo+p
    hi := hi+q
  elabCommand (← `(theorem $result : ModelPrefixBound $data $k $a $(← intTerm lo) $(← intTerm hi) := $prev))

end BandCollapse
