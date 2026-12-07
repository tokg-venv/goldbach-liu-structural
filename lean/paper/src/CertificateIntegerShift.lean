import CertificateIntegerBranch
import CertificateModelPartition

/-! # Sum integer primitive bounds across a signed shift of the actual windows -/

set_option autoImplicit false
namespace BandCollapse

def integerSignedInterval (d : SectionSevenData) (bits k i j m a b R unit : ℕ) :
    Option (ℤ × ℤ) := do
  let n := k*modelBase d bits
  if a≤b ∧ b<n then
    let p ← integerBranchInterval d bits k true i j (a+n) (b+n) R unit
    let q ← integerBranchInterval d bits k false i m (n-b) (n-a) R unit
    return (p.1-q.2,p.2-q.1)
  else none

theorem integerSignedInterval_sound {d : SectionSevenData} (hN : 0<d.modulus) (valid : d.admissible=true)
    {bits k i j m a b R unit : ℕ} (fit : modelWordsFit d bits) (hR : 0<R) (hU : 0<unit)
    {band : ℤ × ℤ} (check : integerSignedInterval d bits k i j m a b R unit=some band) :
    let B := modelBase d bits
    modelShiftPortion d k ((a:ℝ)/B) ((b:ℝ)/B) ∈ Set.Icc ((band.1:ℝ)/unit) ((band.2:ℝ)/unit) := by
  let B := modelBase d bits
  let n := k*B
  by_cases ab : a≤b ∧ b<n
  · cases ep : integerBranchInterval d bits k true i j (a+n) (b+n) R unit with
    | none => simp [integerSignedInterval,←show n=k*modelBase d bits from rfl,ab,ep] at check
    | some p =>
      cases en : integerBranchInterval d bits k false i m (n-b) (n-a) R unit with
      | none => simp [integerSignedInterval,←show n=k*modelBase d bits from rfl,ab,ep,en] at check
      | some q =>
        have e : (p.1-q.2,p.2-q.1)=band := by
          simpa [integerSignedInterval,←show n=k*modelBase d bits from rfl,ab,ep,en] using check
        subst band
        have hp := integerBranchInterval_sound hN valid fit hR hU ep
        have hm := integerBranchInterval_sound hN valid fit hR hU en
        have hB : (0:ℝ)<B := by dsimp [B,modelBase]; positivity
        have add (z : ℕ) : ((z+n:ℕ):ℝ)/B = (z:ℝ)/B+k := by
          dsimp [n]; push_cast; field_simp
        have sub (z : ℕ) (hz : z≤n) : ((n-z:ℕ):ℝ)/B = (k:ℝ)-(z:ℝ)/B := by
          rw [Nat.cast_sub hz]
          dsimp [n]; push_cast; field_simp
        change (∫ y in Set.Icc (↑(a+n)/ (B:ℝ)) (↑(b+n)/(B:ℝ)), modelBranch d k true y) ∈ _ at hp
        change (∫ y in Set.Icc (↑(n-b)/ (B:ℝ)) (↑(n-a)/(B:ℝ)), modelBranch d k false y) ∈ _ at hm
        rw [add,add] at hp
        rw [sub _ ab.2.le,sub _ (ab.1.trans ab.2.le)] at hm
        dsimp only
        rw [modelShiftPortion_eq_branches d k ((div_le_div_iff_of_pos_right hB).2 (by exact_mod_cast ab.1))]
        simp only [Int.cast_sub,sub_div]
        exact ⟨sub_le_sub hp.1 hm.2,sub_le_sub hp.2 hm.1⟩
  · simp [integerSignedInterval,←show n=k*modelBase d bits from rfl,ab] at check

/-- All endpoints are physical coordinates in units of 2^-bits, before division by N.
Each proposed next cut still has to pass the containment tests on both branches. -/
def integerShiftRun (d : SectionSevenData) (bits k R unit : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℤ × ℤ)
  | 0,a,_,_,_ => some (a,0,0)
  | count+1,a,i,j,m => do
    let base : ℤ := k*modelBase d bits
    let f := modelDyadicWord d.lowerNodes bits (i+1)
    let p := (d.modulus:ℤ)*modelDyadicWord d.upperNodes bits (j+1)-base
    let q := base-(d.modulus:ℤ)*modelDyadicWord d.upperNodes bits m
    let s := min f (min p q)
    let step ← integerSignedInterval d bits k i j m a s.toNat R unit
    let tail ← integerShiftRun d bits k R unit count s.toNat
      (if s=f then i+1 else i) (if s=p then j+1 else j) (if s=q then m-1 else m)
    return (tail.1,step.1+tail.2.1,step.2+tail.2.2)

theorem integerShiftRun_sound {d : SectionSevenData} (hN : 0<d.modulus) (valid : d.admissible=true)
    {bits k R unit count a i j m : ℕ} (fit : modelWordsFit d bits) (hR : 0<R) (hU : 0<unit)
    {v : ℕ × ℤ × ℤ} (check : integerShiftRun d bits k R unit count a i j m=some v) :
    let B := modelBase d bits
    modelShiftPortion d k ((a:ℝ)/B) ((v.1:ℝ)/B) ∈
      Set.Icc ((v.2.1:ℝ)/unit) ((v.2.2:ℝ)/unit) := by
  induction count generalizing a i j m v with
  | zero =>
    simp [integerShiftRun] at check
    obtain rfl := check
    simp [modelShiftPortion]
  | succ count ih =>
    let base : ℤ := k*modelBase d bits
    let f := modelDyadicWord d.lowerNodes bits (i+1)
    let p := (d.modulus:ℤ)*modelDyadicWord d.upperNodes bits (j+1)-base
    let q := base-(d.modulus:ℤ)*modelDyadicWord d.upperNodes bits m
    let s := min f (min p q)
    let I := if s=f then i+1 else i
    let J := if s=p then j+1 else j
    let M := if s=q then m-1 else m
    change (do
      let step ← integerSignedInterval d bits k i j m a s.toNat R unit
      let tail ← integerShiftRun d bits k R unit count s.toNat I J M
      pure (tail.1,step.1+tail.2.1,step.2+tail.2.2)) = some v at check
    cases h : integerSignedInterval d bits k i j m a s.toNat R unit with
    | none => simp [h] at check
    | some u =>
      cases z : integerShiftRun d bits k R unit count s.toNat I J M with
      | none => simp [h,z] at check
      | some w =>
        have eq : (w.1,u.1+w.2.1,u.2+w.2.2)=v := by
          simpa [h,z] using check
        subst v
        have hl := integerSignedInterval_sound hN valid fit hR hU h
        have hr := ih z
        dsimp only
        rw [←modelShiftPortion_add d k _ ((s.toNat:ℝ)/modelBase d bits) _]
        simp only [Int.cast_add,add_div]
        exact ⟨add_le_add hl.1 hr.1,add_le_add hl.2 hr.2⟩

end BandCollapse
