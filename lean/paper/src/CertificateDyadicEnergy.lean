import CertificateEnergySums
/-! # Integer upper-energy masses from the exact dyadic words -/
set_option autoImplicit false
namespace BandCollapse

/-- Numerator and positive denominator for the unweighted cubic moment.
The dyadic scale of the nodes and coefficients is constant over the mesh. -/
def upperMomentWords (x v : SampleVector) (i : ℕ) : ℤ × ℤ :=
  let a := x.numerator i
  let b := x.numerator (i+1)
  let dv := v.numerator (i+1)-v.numerator i
  (dv^2*(b+a)*(b^2+a^2),4*(b-a)*((2:ℤ)^x.fractionalBits)^2*((2:ℤ)^v.fractionalBits)^2)

private theorem upperMomentWords_spec (x v : SampleVector) (i : ℕ) (hx : x.val i < x.val (i+1)) :
    let m := upperMomentWords x v i
    0 < m.2 ∧ upperCellMoment (x.val i) (x.val (i+1)) (v.val i) (v.val (i+1))=(m.1:ℚ)/m.2 := by
  have hdx : (0:ℚ)<2^x.fractionalBits := by positivity
  have hnum : x.numerator i < x.numerator (i+1) := by
    unfold SampleVector.val at hx
    exact_mod_cast (div_lt_div_iff_of_pos_right hdx).mp hx
  dsimp only [upperMomentWords]
  constructor
  · positivity
  · let A := (x.numerator i:ℚ)
    let B := (x.numerator (i+1):ℚ)
    let U := (v.numerator i:ℚ)
    let V := (v.numerator (i+1):ℚ)
    let X := (2:ℚ)^x.fractionalBits
    let T := (2:ℚ)^v.fractionalBits
    have hX : X≠0 := by dsimp [X]; positivity
    have hT : T≠0 := by dsimp [T]; positivity
    have hD : B-A ≠ 0 := sub_ne_zero.mpr (by dsimp [A,B]; exact_mod_cast hnum.ne')
    unfold upperCellMoment SampleVector.val
    push_cast
    change ((V/T-U/T)/(B/X-A/X))^2*((((B/X)^4-(A/X)^4)/4)) =
      (V-U)^2*(B+A)*(B^2+A^2)/(4*(B-A)*X^2*T^2)
    rw [← sub_div,← sub_div]
    field_simp [hX,hT,hD]
    ring

/-- Use integer multiplication and one signed division after looking up
the weight of the right endpoint. -/
def upperWordCap (d : SectionSevenData) (grid : EnergyGrid) (i : ℕ) : Option ℤ := do
  let w ← grid.endBound (d.modulus*d.upperNodes.val (i+1))
  let m := upperMomentWords d.upperNodes d.upperValues i
  let num := w.num*m.1*2^48
  let den := (w.den:ℤ)*m.2
  return -((-num)/den)

private theorem upperWordCap_bounds {d : SectionSevenData} (grid : EnergyGrid) (i : ℕ)
    (hx : d.upperNodes.val i < d.upperNodes.val (i+1)) {z : ℤ} (h : upperWordCap d grid i=some z) :
    ∃ c, d.cellCap grid false i=some c ∧ c ≤ z := by
  cases hw : grid.endBound (d.modulus*d.upperNodes.val (i+1)) with
  | none => simp [upperWordCap,hw] at h
  | some w =>
    simp [upperWordCap,hw] at h
    subst z
    let m := upperMomentWords d.upperNodes d.upperValues i
    obtain ⟨pos,eq⟩ := upperMomentWords_spec d.upperNodes d.upperValues i hx
    change 0 < m.2 at pos
    have hd : 0 < (w.den:ℤ)*m.2 := mul_pos (by exact_mod_cast w.den_pos) pos
    let raw := w*upperCellMoment (d.upperNodes.val i) (d.upperNodes.val (i+1)) (d.upperValues.val i)
      (d.upperValues.val (i+1))*2^48
    refine ⟨⌈raw⌉,by simp [raw,SectionSevenData.cellCap,energyCellCeil,hw],Int.ceil_le.mpr ?_⟩
    dsimp only [raw]
    rw [eq]
    change w*((m.1:ℚ)/m.2)*2^48 ≤ _
    have rep : w=(w.num:ℚ)/w.den := (Rat.num_div_den w).symm
    nth_rw 1 [rep]
    have fact : ((w.num:ℚ)/w.den)*(m.1/m.2)*2^48 =
        ((w.num*m.1*2^48:ℤ):ℚ)/(((w.den:ℤ)*m.2:ℤ):ℚ) := by push_cast; ring
    rw [fact]
    apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℚ)<((w.den:ℤ)*m.2:ℤ))).mpr
    have hh := Int.ediv_mul_le (-(w.num*m.1*2^48)) hd.ne'
    exact_mod_cast (show w.num*m.1*2^48 ≤ -((-(w.num*m.1*2^48))/((w.den:ℤ)*m.2))*((w.den:ℤ)*m.2) by linarith)


/-- Sum outward-rounded upper energy masses decoded from dyadic words. -/
def upperWordSum (d : SectionSevenData) (grid : EnergyGrid) (start : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | k+1 => do
    let s ← upperWordSum d grid start k
    let c ← upperWordCap d grid (start+k)
    return s+c

private theorem upperWordSum_bounds {d : SectionSevenData} {grid : EnergyGrid}
    (order : StrictMonoOn d.upperNodes.val (Set.Iic d.upperNodes.lastIndex))
    (start k : ℕ) (hk : start+k ≤ d.upperNodes.lastIndex) {z : ℤ}
    (h : upperWordSum d grid start k=some z) :
    ∃ c, energySumCeil d grid false start k=some c ∧ c≤z := by
  induction k generalizing z with
  | zero =>
    simp [upperWordSum] at h
    subst z
    exact ⟨0,rfl,le_rfl⟩
  | succ k ih =>
    cases prev : upperWordSum d grid start k with
    | none => simp [upperWordSum,prev] at h
    | some s =>
      cases ht : upperWordCap d grid (start+k) with
      | none => simp [upperWordSum,prev,ht] at h
      | some t =>
        simp [upperWordSum,prev,ht] at h
        subst z
        obtain ⟨a,ha,la⟩ := ih (by omega) prev
        have hx := order (show start+k ≤ d.upperNodes.lastIndex by omega) (show start+k+1 ≤ d.upperNodes.lastIndex by omega) (Nat.lt_succ_self (start+k))
        obtain ⟨b,hb,lb⟩ := upperWordCap_bounds grid (start+k) hx ht
        exact ⟨a+b,by simp [energySumCeil,ha,hb],add_le_add la lb⟩

theorem check_upper_word_sum {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    (start count : ℕ) (cap : ℤ) (hc : start+count≤d.cellCount false)
    (test : (upperWordSum d grid start count).any (fun c => decide (c≤cap))=true) :
    EnergySumBound d α false start count cap := by
  apply check_energy_sum valid hn adm false start count cap hc
  cases e : upperWordSum d grid start count with
  | none => simp [e] at test
  | some z =>
    simp [e] at test
    simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
    obtain ⟨c,found,le⟩ := upperWordSum_bounds (sampleVector_strictMono adm.1.2) start count hc e
    simp [found,le.trans test]

end BandCollapse
