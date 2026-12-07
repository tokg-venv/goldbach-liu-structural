import CertificateLowerEnergyMesh

/-! # Verify consecutive lower-window energies on an indexed weight grid -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

/-- Read a positive physical node in units of 2^-96. The caller checks
its equality to the original rational coordinate before using it. -/
private def physicalWord (x : SampleVector) (i : ℕ) : ℕ :=
  (x.numerator i).toNat * 2^(96-x.fractionalBits)

private def physicalMesh (d : SectionSevenData) (base : WeightKnotBand) (stride i offset : ℕ) :
    LowerEnergyMesh :=
  ⟨base,offset,stride,physicalWord d.lowerNodes i,physicalWord d.lowerNodes (i+1)⟩

/-- Stop at the first geometric interval reaching the segment's right
endpoint. Insufficient fuel produces no certificate. -/
private def coverLength (m : LowerEnergyMesh) (j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n+1 => if m.right ≤ m.coord (j+2) then some (j+1) else coverLength m (j+1) n

private def matchesSegment (m : LowerEnergyMesh) (d : SectionSevenData) (i k : ℕ) : Bool :=
  decide (0 < m.left ∧ 0 < m.right ∧ m.position 1=d.lowerNodes.val i ∧
    m.position (k+1)=d.lowerNodes.val (i+1) ∧ d.lowerNodes.val i≤d.lowerNodes.val (i+1))

/-- Output the final grid offset and the two directed sums. Adjacent
physical segments may use the same geometric interval. -/
def lowerMeshRun (d : SectionSevenData) (base : WeightKnotBand) (stride fuel start offset : ℕ) :
    ℕ → Option (ℕ × ℤ × ℤ)
  | 0 => some (offset,0,0)
  | n+1 => do
    let prev ← lowerMeshRun d base stride fuel start offset n
    let m := physicalMesh d base stride (start+n) prev.1
    let k ← coverLength m 0 fuel
    guard (matchesSegment m d (start+n) k)
    let mass ← m.sum d (start+n) k
    return (prev.1+k-1,prev.2.1+mass.1,prev.2.2+mass.2)

def LowerMeshMassBounds (d : SectionSevenData) (start count : ℕ) (l u : ℤ) : Prop :=
  (∑ j ∈ Finset.range count, d.cellMass (1/Real.log d.modulus) true (start+j)) ∈
    Set.Icc ((l:ℝ)/10^18) ((u:ℝ)/10^18)

private theorem run_sound {d : SectionSevenData} {base : WeightKnotBand}
    (hp : 2/Real.log d.modulus ∈ Set.Icc 0 1) (hl : 0<base.lo)
    (hc : base.Covers (2^96) ((2:ℝ)^(2/Real.log d.modulus)))
    (stride fuel start offset n : ℕ) {z : ℕ × ℤ × ℤ}
    (check : lowerMeshRun d base stride fuel start offset n=some z) :
    LowerMeshMassBounds d start n z.2.1 z.2.2 := by
  induction n generalizing z with
  | zero =>
    simp [lowerMeshRun] at check
    subst z
    simp [LowerMeshMassBounds]
  | succ n ih =>
    cases h : lowerMeshRun d base stride fuel start offset n with
    | none => simp [lowerMeshRun,h] at check
    | some prev =>
      let m := physicalMesh d base stride (start+n) prev.1
      have meshEq : physicalMesh d base stride (start+n) prev.1 = m := rfl
      cases e : coverLength m 0 fuel with
      | none => simp [lowerMeshRun,h,meshEq,e] at check
      | some k =>
        by_cases ok : matchesSegment m d (start+n) k
        · cases cell : m.sum d (start+n) k with
          | none => simp [lowerMeshRun,h,meshEq,e,ok,cell] at check
          | some mass =>
            simp [lowerMeshRun,h,meshEq,e,ok,cell] at check
            subst z
            obtain ⟨a,b,first,last,ordered⟩ := of_decide_eq_true ok
            have one := m.checked_full_cell d (start+n) k hp hl hc a b first last ordered mass.1 mass.2
              (by simp [cell])
            have earlier := ih h
            unfold LowerMeshMassBounds at earlier ⊢
            rw [Finset.sum_range_succ,Int.cast_add,Int.cast_add,add_div,add_div]
            exact ⟨add_le_add earlier.1 one.1,add_le_add earlier.2 one.2⟩
        · simp [lowerMeshRun,h,meshEq,e,ok] at check

theorem check_lower_mesh_run {d : SectionSevenData} {base : WeightKnotBand}
    (hp : 2/Real.log d.modulus ∈ Set.Icc 0 1) (hl : 0<base.lo)
    (hc : base.Covers (2^96) ((2:ℝ)^(2/Real.log d.modulus)))
    (stride fuel start offset count : ℕ) (l u : ℤ)
    (check : (lowerMeshRun d base stride fuel start offset count).any
      (fun z => z.2.1 == l && z.2.2 == u)=true) : LowerMeshMassBounds d start count l u := by
  cases e : lowerMeshRun d base stride fuel start offset count with
  | none => simp [e] at check
  | some z =>
    simp [e] at check
    obtain ⟨rfl,rfl⟩ := check
    exact run_sound hp hl hc _ _ _ _ _ e

theorem append_lower_mesh_bounds {d : SectionSevenData} {start a b : ℕ} {l u L U : ℤ}
    (left : LowerMeshMassBounds d start a l u) (right : LowerMeshMassBounds d (start+a) b L U) :
    LowerMeshMassBounds d start (a+b) (l+L) (u+U) := by
  unfold LowerMeshMassBounds at *
  simp only [Finset.sum_range_add,Int.cast_add,add_div,←Nat.add_assoc]
  exact ⟨add_le_add left.1 right.1,add_le_add left.2 right.2⟩

theorem packed_lower_mesh_energy {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {l u : ℤ} (hl : 0≤l) (h : LowerMeshMassBounds d 0 (d.cellCount true) l u) :
    d.lowerEnergy (1/Real.log d.modulus) (1/8) ∈ Set.Icc
      (((l:ℝ)/10^18)/(d.modulus*(2*3.14159265358979323847)))
      (((u:ℝ)/10^18)/(d.modulus*(2*3.14159265358979323846))) := by
  rw [packed_lowerEnergy_sum d hn adm]
  simp only [LowerMeshMassBounds,Nat.zero_add] at h
  have lp : 0≤(l:ℝ)/10^18 := div_nonneg (by exact_mod_cast hl) (by norm_num)
  have sp := lp.trans h.1
  have np : (0:ℝ)<d.modulus := by exact_mod_cast hn
  exact ⟨div_le_div₀ sp h.1 (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_d20]) np.le),
    div_le_div₀ (sp.trans h.2) h.2 (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_d20]) np.le)⟩

open Lean Elab Command
declare_syntax_cat lowerMeshRow
syntax "(" num "," num "," num "," num ")" : lowerMeshRow

/-- Count, initial grid offset and both integer totals for each block.
Only the initial offset is a search hint; both endpoints of every physical
segment and all of its subcell bounds are checked. -/
elab "certify_lower_mesh " result:ident " on " data:ident " with " exp:ident base:ident
    " stride " stride:num " fuel " fuel:num " blocks " "[" rows:lowerMeshRow,* "]" : command => do
  let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let mut start := 0
  let mut lo := 0
  let mut hi := 0
  let mut previous : TSyntax `term ← `(show LowerMeshMassBounds $data 0 0 0 0 from by simp [LowerMeshMassBounds])
  for row in rows.getElems do
    let `(lowerMeshRow| ($count:num,$offset:num,$l:num,$u:num)) := row | throwError "invalid lower energy block"
    let name := mkIdent (result.getId.appendAfter ("_to"++toString (start+count.getNat)))
    let piece ← `(check_lower_mesh_run (d:=$data) (by
      have bounds := $exp
      exact ⟨le_trans (by norm_num) bounds.1,bounds.2.trans (by norm_num)⟩) (by decide) $base
      $stride $fuel $(num start) $offset $count $l $u (by decide +kernel))
    elabCommand (← `(private theorem $name : LowerMeshMassBounds $data 0 $(num (start+count.getNat))
        $(num (lo+l.getNat)) $(num (hi+u.getNat)) :=
      append_lower_mesh_bounds (start:=0) (a:=$(num start)) (b:=$count) (l:=$(num lo)) (u:=$(num hi))
        (L:=$l) (U:=$u) $previous $piece))
    start := start+count.getNat
    lo := lo+l.getNat
    hi := hi+u.getNat
    previous := name
  elabCommand (← `(theorem $result : LowerMeshMassBounds $data 0 $(num start) $(num lo) $(num hi) := $previous))

end BandCollapse
