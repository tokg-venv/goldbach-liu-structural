import CertificateEnergyCells
/-! # Finite upper certificates for both normalized Hardy energies -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

def SectionSevenData.cellCap (d : SectionSevenData) (grid : EnergyGrid) (lower : Bool) (i : ℕ) : Option ℤ :=
  let x := if lower then d.lowerNodes else d.upperNodes
  let v := if lower then d.lowerValues else d.upperValues
  energyCellCeil grid d.modulus lower (x.val i) (x.val (i+1)) (v.val i) (v.val (i+1))

def SectionSevenData.cellMass (d : SectionSevenData) (α : ℝ) (lower : Bool) (i : ℕ) : ℝ :=
  let x := if lower then d.lowerNodes else d.upperNodes
  let v := if lower then d.lowerValues else d.upperValues
  let a : ℝ := x.val i
  let b : ℝ := x.val (i+1)
  let f : ℝ := v.val i
  let g : ℝ := v.val (i+1)
  if lower then
    ∫ m in Set.Icc a b, m^(2*α)/(1+m^(-2*((1/8:ℝ)-α))) * ((f-(g-f)/(b-a)*(a+m))/2)^2
  else ((g-f)/(b-a))^2 * ∫ y in Set.Icc a b, rieszIntervalWeight d.modulus α (1/8) (x.val 0) y

def SectionSevenData.cellCount (d : SectionSevenData) (lower : Bool) : ℕ :=
  (if lower then d.lowerNodes else d.upperNodes).lastIndex

private theorem cellCap_sound {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hN : 0<d.modulus) (adm : d.admissible=true)
    (lower : Bool) (i : ℕ) (hi : i<d.cellCount lower) {z : ℤ}
    (hz : d.cellCap grid lower i=some z) : d.cellMass α lower i ≤ (z:ℝ)/2^48 := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have hL := sampleVector_strictMono adm.1.1
  have hU := sampleVector_strictMono adm.1.2
  have hstart := adm.2.2.2.1
  have hsep := adm.2.2.2.2.1
  cases lower with
  | true =>
    change i<d.lowerNodes.lastIndex at hi
    have ha := hstart.trans_le (hL.monotoneOn (by simp) hi.le (Nat.zero_le _))
    exact lowerCellCeil_sound valid d.modulus ha (hL hi.le hi (Nat.lt_succ_self i)).le hz
  | false =>
    change i<d.upperNodes.lastIndex at hi
    have hx := hL.monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
      (by simp [SampleVector.lastIndex]) (Nat.zero_le d.lowerNodes.lastIndex)
    have hg := (div_pos (hstart.trans_le hx) (by exact_mod_cast hN : 0<(d.modulus:ℚ))).trans hsep
    exact upperCellCeil_sound valid hN hg (hU.monotoneOn (by simp) hi.le (Nat.zero_le _))
      (hU hi.le hi (Nat.lt_succ_self i)).le hz

theorem packed_lowerEnergy_sum (d : SectionSevenData) (hN : 0<d.modulus) (adm : d.admissible=true) (α : ℝ) :
    d.lowerEnergy α (1/8) =
      (∑ i ∈ Finset.range (d.cellCount true), d.cellMass α true i)/(d.modulus*(2*Real.pi)) := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have hL := sampleVector_strictMono adm.1.1
  have hx : StrictMonoOn (fun i => (d.lowerNodes.val i:ℝ)) (Set.Iic d.lowerNodes.lastIndex) :=
    fun _ hi _ hj hij => Rat.cast_lt.mpr (hL hi hj hij)
  have h := nodalWindow_physical_energy (v:=fun i => (d.lowerValues.val i:ℝ))
    (N:=(d.modulus:ℝ)) (α:=α) (β:=1/8) hx (by exact_mod_cast hN)
    (by exact_mod_cast adm.2.2.2.1) (by exact_mod_cast adm.2.2.2.2.2.1)
    (by exact_mod_cast adm.2.2.2.2.2.2.1)
  unfold SectionSevenData.lowerEnergy packedInterpolant
  dsimp only at h ⊢
  rw [h]
  simp only [SectionSevenData.cellCount,SectionSevenData.cellMass,ite_true]
  ring

theorem packed_upperEnergy_sum (d : SectionSevenData) (hN : 0<d.modulus) (adm : d.admissible=true) (α : ℝ) :
    d.upperEnergy α (1/8) =
      (∑ i ∈ Finset.range (d.cellCount false), d.cellMass α false i)/(2*Real.pi) := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have hL := sampleVector_strictMono adm.1.1
  have hU := sampleVector_strictMono adm.1.2
  have hx : StrictMonoOn (fun i => (d.upperNodes.val i:ℝ)) (Set.Iic d.upperNodes.lastIndex) :=
    fun _ hi _ hj hij => Rat.cast_lt.mpr (hU hi hj hij)
  have hx0 := hL.monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
    (by simp [SampleVector.lastIndex]) (Nat.zero_le d.lowerNodes.lastIndex)
  have hg := (div_pos (adm.2.2.2.1.trans_le hx0) (by exact_mod_cast hN : 0<(d.modulus:ℚ))).trans adm.2.2.2.2.1
  have h := nodalWindow_slope_energy (v:=fun i => (d.upperValues.val i:ℝ))
    hx (rieszIntervalWeight_continuous (by exact_mod_cast hN : 0<(d.modulus:ℝ)) (Rat.cast_pos.mpr hg) α (1/8))
    (by exact_mod_cast adm.2.2.2.2.2.2.2.1) (by exact_mod_cast adm.2.2.2.2.2.2.2.2)
  exact congrArg (·/(2*Real.pi)) h

/-- A common integer scale prevents accumulation of unrelated rational
denominators across large runs of consecutive mesh cells. -/
def energySumCeil (d : SectionSevenData) (grid : EnergyGrid) (lower : Bool) (start : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | k+1 => do
    let s ← energySumCeil d grid lower start k
    let t ← d.cellCap grid lower (start+k)
    return s+t

def EnergySumBound (d : SectionSevenData) (α : ℝ) (lower : Bool) (start count : ℕ) (cap : ℤ) : Prop :=
  (∑ k ∈ Finset.range count, d.cellMass α lower (start+k)) ≤ (cap:ℝ)/2^48

private theorem energySumCeil_sound {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    (lower : Bool) (start count : ℕ) (hc : start+count≤d.cellCount lower) {c : ℤ}
    (h : energySumCeil d grid lower start count=some c) : EnergySumBound d α lower start count c := by
  unfold EnergySumBound
  induction count generalizing c with
  | zero =>
    simp [energySumCeil] at h
    subst c
    simp
  | succ k ih =>
    cases hp : energySumCeil d grid lower start k with
    | none => simp [energySumCeil,hp] at h
    | some s =>
      cases ht : d.cellCap grid lower (start+k) with
      | none => simp [energySumCeil,hp,ht] at h
      | some t =>
        simp [energySumCeil,hp,ht] at h
        subst c
        rw [Finset.sum_range_succ,Int.cast_add,add_div]
        exact add_le_add (ih (by omega) hp) (cellCap_sound valid hn adm lower _ (by omega) ht)

theorem check_energy_sum {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    (lower : Bool) (start count : ℕ) (cap : ℤ) (hc : start+count≤d.cellCount lower)
    (h : (energySumCeil d grid lower start count).any (fun c => decide (c≤cap))=true) :
    EnergySumBound d α lower start count cap := by
  cases e : energySumCeil d grid lower start count with
  | none => simp [e] at h
  | some z =>
    simp [e] at h
    exact (energySumCeil_sound valid hn adm lower start count hc e).trans
      (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity))

theorem join_energy_sums {d : SectionSevenData} {α : ℝ} {lower : Bool} {start a b : ℕ} {l r : ℤ}
    (hl : EnergySumBound d α lower start a l) (hr : EnergySumBound d α lower (start+a) b r) :
    EnergySumBound d α lower start (a+b) (l+r) := by
  unfold EnergySumBound
  rw [Finset.sum_range_add,Int.cast_add,add_div]
  simp only [← Nat.add_assoc]
  exact add_le_add hl hr

theorem lowerEnergy_le_of_cap {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {α : ℝ} {c : ℤ} (nonneg : 0≤c) (h : EnergySumBound d α true 0 (d.cellCount true) c) :
    d.lowerEnergy α (1/8) ≤ ((c:ℝ)/2^48)/(d.modulus*(2*3.14159)) := by
  rw [packed_lowerEnergy_sum d hn adm]
  have hpi : (3.14159:ℝ)≤Real.pi := le_trans (by norm_num) Real.pi_gt_d20.le
  apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  simpa only [EnergySumBound,Nat.zero_add] using h

theorem upperEnergy_le_of_cap {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {α : ℝ} {c : ℤ} (nonneg : 0≤c) (h : EnergySumBound d α false 0 (d.cellCount false) c) :
    d.upperEnergy α (1/8) ≤ ((c:ℝ)/2^48)/(2*3.14159) := by
  rw [packed_upperEnergy_sum d hn adm]
  have hpi : (3.14159:ℝ)≤Real.pi := le_trans (by norm_num) Real.pi_gt_d20.le
  apply div_le_div₀ (by positivity) _ (by norm_num) (by linarith)
  simpa only [EnergySumBound,Nat.zero_add] using h

end BandCollapse
