import CertificatePhysicalSubcell
import CertificateIndexedWeight

/-! # Integrating one complete lower-window segment on a geometric mesh -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

/-- The physical coordinates left and right are integers in units of 2^-96.
Grid indices are stride times offset+j. -/
structure LowerEnergyMesh where
  base : WeightKnotBand
  offset : ℕ
  stride : ℕ
  left : ℕ
  right : ℕ

namespace LowerEnergyMesh

def state (m : LowerEnergyMesh) (j : ℕ) := indexedWeightState m.base (m.stride*(m.offset+j))
def coord (m : LowerEnergyMesh) (j : ℕ) := (m.state j).x.hi
def clip (m : LowerEnergyMesh) (j : ℕ) := min m.right (max m.left (m.coord j))
def position (m : LowerEnergyMesh) (j : ℕ) : ℚ := (m.clip j:ℚ)/2^96
def band (m : LowerEnergyMesh) (j : ℕ) := (m.state j).node (2^96)
def validNode (m : LowerEnergyMesh) (j : ℕ) : Bool :=
  let v := m.state j
  decide (0 < v.x.lo ∧ 0 < v.a.lo+v.b.lo)

def lowerWeight (m : LowerEnergyMesh) (j x : ℕ) : ℚ :=
  (roundedWeightChord (m.coord (j+1)) (m.coord (j+2)) x (m.band (j+1)).lo (m.band (j+2)).lo:ℚ)/2^96
def upperWeight (m : LowerEnergyMesh) (j x : ℕ) : ℚ :=
  (roundedWeightTangent (m.coord j) (m.coord (j+1)) x (m.band j).lo (m.band (j+1)).hi:ℚ)/2^96

def cell (m : LowerEnergyMesh) (d : SectionSevenData) (i j : ℕ) : Option (ℤ × ℤ) := do
  let c := m.coord j
  let a := m.coord (j+1)
  let b := m.coord (j+2)
  let u := m.clip (j+1)
  let v := m.clip (j+2)
  guard (m.validNode j && m.validNode (j+1) && m.validNode (j+2))
  guard (0<c ∧ c<a ∧ a<b ∧ a≤u ∧ u≤v ∧ v≤b)
  let moment := lowerSegmentMoment d i (m.position (j+1)) (m.position (j+2))
  return (⌊moment (m.lowerWeight j u) (m.lowerWeight j v)*10^18⌋,
    ⌈moment (m.upperWeight j u) (m.upperWeight j v)*10^18⌉)

def sum (m : LowerEnergyMesh) (d : SectionSevenData) (i : ℕ) : ℕ → Option (ℤ × ℤ)
  | 0 => some (0,0)
  | k+1 => do
    let a ← m.sum d i k
    let b ← m.cell d i k
    return (a.1+b.1,a.2+b.2)

private theorem cell_sound {m : LowerEnergyMesh} {d : SectionSevenData} {i j : ℕ}
    (hp : 2/Real.log d.modulus ∈ Set.Icc 0 1) (hl : 0 < m.base.lo)
    (hc : m.base.Covers (2^96) ((2:ℝ)^(2/Real.log d.modulus))) {z : ℤ × ℤ}
    (check : m.cell d i j=some z) :
    lowerSegmentEnergy d (1/Real.log d.modulus) i (m.position (j+1)) (m.position (j+2)) ∈
      Set.Icc ((z.1:ℝ)/10^18) ((z.2:ℝ)/10^18) := by
  by_cases hnodes : m.validNode j && m.validNode (j+1) && m.validNode (j+2)
  · by_cases geom : 0 < m.coord j ∧ m.coord j < m.coord (j+1) ∧ m.coord (j+1) < m.coord (j+2) ∧
        m.coord (j+1) ≤ m.clip (j+1) ∧ m.clip (j+1) ≤ m.clip (j+2) ∧ m.clip (j+2) ≤ m.coord (j+2)
    · simp [cell,hnodes,geom] at check
      subst z
      simp only [Bool.and_eq_true] at hnodes
      obtain ⟨cp,ca,ab,au,uv,vb⟩ := geom
      have node (k : ℕ) (ok : m.validNode k=true) :
          (m.band k).Covers (2^96) (geometricWeight (2/Real.log d.modulus) (1/4)
            ((m.coord k:ℝ)/(2^96:ℕ))) := by
        obtain ⟨x,den⟩ := of_decide_eq_true ok
        exact indexedWeightNode hp hl hc _ x den
      have w := fun t (ht : t ∈ Set.Icc (0:ℝ) 1) =>
        archive_weight_subcell (N:=d.modulus) hp cp ca ab ⟨au,uv.trans vb⟩ ⟨au.trans uv,vb⟩
          (node _ hnodes.1.1) (node _ hnodes.1.2) (node _ hnodes.2) ht
      have pos : 0 < m.position (j+1) := div_pos (by exact_mod_cast ((cp.trans ca).trans_le au)) (by norm_num)
      have order : m.position (j+1) ≤ m.position (j+2) :=
        div_le_div_of_nonneg_right (by exact_mod_cast uv) (by norm_num)
      have energy := lowerSegmentEnergy_enclose d (1/Real.log d.modulus) i pos order
        (p:=m.lowerWeight j (m.clip (j+1))) (q:=m.lowerWeight j (m.clip (j+2)))
        (P:=m.upperWeight j (m.clip (j+1))) (Q:=m.upperWeight j (m.clip (j+2))) (by
          intro t ht
          simpa only [position,lowerWeight,upperWeight,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,
            Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,mul_one_div] using w t ht)
      have down (q : ℚ) : (⌊q*10^18⌋:ℝ)/10^18 ≤ (q:ℝ) := by
        apply (div_le_iff₀ (by norm_num)).mpr
        have h := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le (q*(10:ℚ)^(18:ℕ)))
        push_cast at h
        exact h
      have up (q : ℚ) : (q:ℝ)≤(⌈q*10^18⌉:ℝ)/10^18 := by
        apply (le_div_iff₀ (by norm_num)).mpr
        have h := (Rat.cast_le (K:=ℝ)).mpr (Int.le_ceil (q*(10:ℚ)^(18:ℕ)))
        push_cast at h
        exact h
      exact ⟨(down _).trans energy.1,energy.2.trans (up _)⟩
    · simp [cell,hnodes,geom] at check
  · simp [cell,hnodes] at check

private theorem sum_sound {m : LowerEnergyMesh} {d : SectionSevenData} (i k : ℕ)
    (hp : 2/Real.log d.modulus ∈ Set.Icc 0 1) (hl : 0 < m.base.lo)
    (hc : m.base.Covers (2^96) ((2:ℝ)^(2/Real.log d.modulus))) (hL : 0 < m.left) (hR : 0 < m.right)
    {z : ℤ × ℤ} (check : m.sum d i k=some z) :
    lowerSegmentEnergy d (1/Real.log d.modulus) i (m.position 1) (m.position (k+1)) ∈
      Set.Icc ((z.1:ℝ)/10^18) ((z.2:ℝ)/10^18) := by
  have pos (j : ℕ) : (0:ℝ) < m.position j := Rat.cast_pos.mpr (div_pos (by
    exact_mod_cast lt_min hR (hL.trans_le (le_max_left m.left (m.coord j)))) (by norm_num))
  induction k generalizing z with
  | zero =>
    simp [sum] at check
    subst z
    simp [lowerSegmentEnergy]
  | succ k ih =>
    cases h : m.sum d i k with
    | none => simp [sum,h] at check
    | some a =>
      cases e : m.cell d i k with
      | none => simp [sum,h,e] at check
      | some b =>
        simp [sum,h,e] at check
        subst z
        rw [← lowerSegmentEnergy_add d _ i (pos 1) (pos (k+1)) (pos (k+2)),
          Int.cast_add,Int.cast_add,add_div,add_div]
        have right := cell_sound hp hl hc e
        exact ⟨add_le_add (ih h).1 right.1,add_le_add (ih h).2 right.2⟩

/-- Verify all geometric subcells between two successive knots of the
original lower window and return a two-sided bound on its entire cell mass. -/
theorem checked_full_cell (m : LowerEnergyMesh) (d : SectionSevenData) (i k : ℕ)
    (hp : 2/Real.log d.modulus ∈ Set.Icc 0 1) (hl : 0 < m.base.lo)
    (hc : m.base.Covers (2^96) ((2:ℝ)^(2/Real.log d.modulus))) (hL : 0 < m.left) (hR : 0 < m.right)
    (start : m.position 1=d.lowerNodes.val i) (stop : m.position (k+1)=d.lowerNodes.val (i+1))
    (order : d.lowerNodes.val i≤d.lowerNodes.val (i+1)) (l u : ℤ)
    (check : (m.sum d i k).any (fun z => z.1 == l && z.2 == u)=true) :
    d.cellMass (1/Real.log d.modulus) true i ∈ Set.Icc ((l:ℝ)/10^18) ((u:ℝ)/10^18) := by
  cases e : m.sum d i k with
  | none => simp [e] at check
  | some v =>
    obtain ⟨l',r'⟩ := v
    simp [e] at check
    obtain ⟨rfl,rfl⟩ := check
    have h := sum_sound i k hp hl hc hL hR e
    rwa [start,stop,lowerSegmentEnergy_full d _ _ order] at h

end LowerEnergyMesh

export LowerEnergyMesh (checked_full_cell)

end BandCollapse
