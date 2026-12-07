import CertificateEnergySums

/-! # Lower bounds from disjoint blocks of the physical energy meshes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private def windowWeight (α x : ℝ) := x^(2*α)/(1+x^(-2*((1/8:ℝ)-α)))

private theorem lower_power (X U : ℚ) (p q : ℕ) (hX : 0<X) (hq : 0<q)
    (check : U^q ≤ X^p) : (U:ℝ) ≤ (X:ℝ)^((p:ℝ)/q) := by
  apply le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg (Rat.cast_nonneg.mpr hX.le) _)
  have hh : (0:ℝ)<q := by exact_mod_cast hq
  rw [← Real.rpow_mul_natCast (Rat.cast_nonneg.mpr hX.le),div_mul_cancel₀ _ hh.ne',Real.rpow_natCast]
  exact_mod_cast check

/-- The block starts at X. The two rational root proposals are verified
by integer powers before the harmonic mean is used anywhere in the block. -/
private theorem block_weight {grid : EnergyGrid} {α : ℝ} (valid : GridSupports grid α)
    (X U V : ℚ) (positive : 0<X ∧ 0<U ∧ 0<V)
    (powers : (if 1≤X then U^grid.lowQ ≤ X^grid.lowP else U^grid.highQ ≤ X^grid.highP) ∧ V^4≤X)
    {x : ℝ} (hx : (X:ℝ)≤x) : ((U*V/(U+V):ℚ):ℝ) ≤ windowWeight α x := by
  obtain ⟨hX,hU,hV⟩ := positive
  have Xpos : (0:ℝ)<X := Rat.cast_pos.mpr hX
  have hA : (U:ℝ) ≤ (X:ℝ)^(2*α) := by
    rcases le_or_gt 1 X with h|h
    · exact (lower_power _ _ _ _ hX valid.lowDen (by simpa [h] using powers.1)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) valid.exponent.1)
    · exact (lower_power _ _ _ _ hX valid.highDen (by simpa [not_le.mpr h] using powers.1)).trans
        (Real.rpow_le_rpow_of_exponent_ge Xpos (by exact_mod_cast h.le) valid.exponent.2)
  have hB : (V:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
    simpa using lower_power X V 1 4 hX (by decide) (by simpa using powers.2)
  let A := (X:ℝ)^(2*α)
  let B := (X:ℝ)^(1/4:ℝ)
  have ha : 0<A := Real.rpow_pos_of_pos Xpos _
  have hb : 0<B := Real.rpow_pos_of_pos Xpos _
  have hu := Rat.cast_pos (K:=ℝ) |>.mpr hU
  have hv := Rat.cast_pos (K:=ℝ) |>.mpr hV
  apply le_trans _ (monotoneOn_certificate_weight valid.nonneg valid.ordered Xpos (Xpos.trans_le hx) hx)
  dsimp only
  rw [show -2*((1/8:ℝ)-α)=2*α-1/4 by ring,Real.rpow_sub Xpos]
  change _ ≤ A/(1+A/B)
  rw [show 1+A/B=(A+B)/B by field_simp; ring,div_div_eq_mul_div]
  push_cast
  apply (div_le_div_iff₀ (add_pos hu hv) (add_pos ha hb)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hb.le hv.le),
    mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg ha.le hu.le)]

private theorem lower_cell_minorant {α : ℝ} {a b u v W : ℚ} (ha : 0<a) (hab : a≤b)
    (hα : 0≤α) (hs : α≤1/8) (hw : (W:ℝ) ≤ windowWeight α a) :
    ((W*lowerCellMoment a b u v:ℚ):ℝ) ≤
      ∫ m in Set.Icc (a:ℝ) (b:ℝ), m^(2*α)/(1+m^(-2*((1/8:ℝ)-α))) *
        (((u:ℝ)-(v-u)/(b-a)*(a+m))/2)^2 := by
  let s : ℝ := ((v:ℝ)-u)/(b-a)
  let c : ℝ := ((u:ℝ)-s*a)/2
  let d : ℝ := -s/2
  have id (m : ℝ) : ((u:ℝ)-(v-u)/(b-a)*(a+m))/2=c+d*m := by dsimp [c,d,s]; ring
  have h := (physical_cell_energy_enclosure hα hs (Rat.cast_pos.mpr ha) (Rat.cast_le.mpr hab) c d).1
  have bm : (0:ℝ)≤(((b:ℝ)-a)/3*((c+d*a)^2+(c+d*a)*(c+d*b)+(c+d*b)^2)) := by
    apply mul_nonneg (by have hb := (Rat.cast_le (K:=ℝ)).mpr hab; linarith)
    nlinarith only [sq_nonneg (c+d*(a:ℝ)),sq_nonneg (c+d*(b:ℝ)),sq_nonneg ((c+d*(a:ℝ))+(c+d*(b:ℝ)))]
  simp_rw [id]
  apply le_trans _ h
  apply le_trans _ (mul_le_mul_of_nonneg_right hw bm)
  apply le_of_eq
  unfold lowerCellMoment
  push_cast
  dsimp only [c,d,s]
  ring

private theorem upper_cell_minorant {N : ℕ} {α : ℝ} {a b u v g W : ℚ} (hg : 0<g)
    (hga : g≤a) (hab : a≤b) (hN : 0<N) (hα : 0≤α) (hs : α≤1/8)
    (hw : (W:ℝ) ≤ windowWeight α (N*(a:ℝ))) :
    ((W*upperCellMoment a b u v:ℚ):ℝ) ≤
      (((v:ℝ)-u)/(b-a))^2*(∫ y in Set.Icc (a:ℝ) (b:ℝ), rieszIntervalWeight N α (1/8) g y) := by
  have ha := (Rat.cast_pos (K:=ℝ)).mpr (hg.trans_le hga)
  have hab' := (Rat.cast_le (K:=ℝ)).mpr hab
  have h := (upper_cell_energy_enclosure (by exact_mod_cast hN : (0:ℝ)<N) hα hs ha hab').1
  have eq : (∫ y in Set.Icc (a:ℝ) (b:ℝ), rieszIntervalWeight N α (1/8) g y) =
      ∫ y in Set.Icc (a:ℝ) (b:ℝ), windowWeight α (N*y)*y^3 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    rw [rieszIntervalWeight,max_eq_right ((Rat.cast_le.mpr hga).trans hy.1)]
    unfold windowWeight
    ring
  have mpos : 0≤((b:ℝ)^4-(a:ℝ)^4)/4 := by
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab' _)) (by norm_num)
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hw mpos).trans h) (sq_nonneg _))
  apply le_of_eq
  unfold upperCellMoment
  push_cast
  ring

private def cellLeft (d : SectionSevenData) (lower : Bool) (i : ℕ) : ℚ :=
  if lower then d.lowerNodes.val i else d.modulus*d.upperNodes.val i

private def cellMoment (d : SectionSevenData) (lower : Bool) (i : ℕ) : ℚ :=
  if lower then lowerCellMoment (d.lowerNodes.val i) (d.lowerNodes.val (i+1))
    (d.lowerValues.val i) (d.lowerValues.val (i+1))
  else upperCellMoment (d.upperNodes.val i) (d.upperNodes.val (i+1))
    (d.upperValues.val i) (d.upperValues.val (i+1))

private theorem cell_minorant {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    (lower : Bool) (i : ℕ) (hi : i<d.cellCount lower) (w : ℚ)
    (hw : 0<cellLeft d lower i → (w:ℝ)≤windowWeight α (cellLeft d lower i)) :
    ((w*cellMoment d lower i:ℚ):ℝ) ≤ d.cellMass α lower i := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have hL := sampleVector_strictMono adm.1.1
  have hU := sampleVector_strictMono adm.1.2
  have hstart := adm.2.2.2.1
  cases lower with
  | true =>
    change i<d.lowerNodes.lastIndex at hi
    have ha := hstart.trans_le (hL.monotoneOn (by simp) hi.le (Nat.zero_le _))
    exact lower_cell_minorant ha (hL hi.le hi (Nat.lt_succ_self i)).le valid.nonneg valid.ordered (hw ha)
  | false =>
    change i<d.upperNodes.lastIndex at hi
    have hx := hL.monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
      (by simp [SampleVector.lastIndex]) (Nat.zero_le d.lowerNodes.lastIndex)
    have hg := (div_pos (hstart.trans_le hx) (by exact_mod_cast hn : 0<(d.modulus:ℚ))).trans adm.2.2.2.2.1
    have hga := hU.monotoneOn (by simp) hi.le (Nat.zero_le _)
    have hleft : 0 < cellLeft d false i := mul_pos (by exact_mod_cast hn) (hg.trans_le hga)
    apply upper_cell_minorant hg hga (hU hi.le hi (Nat.lt_succ_self i)).le hn valid.nonneg valid.ordered
    simpa only [cellLeft,Bool.false_eq_true,ite_false,Rat.cast_mul,Rat.cast_natCast] using hw hleft

private theorem mass_nonneg {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    (lower : Bool) (i : ℕ) (hi : i<d.cellCount lower) : 0≤d.cellMass α lower i := by
  have h := cell_minorant valid hn adm lower i hi 0 (fun hp => by
    have hx := Rat.cast_pos (K:=ℝ) |>.mpr hp
    simp only [Rat.cast_zero,windowWeight]
    positivity)
  simpa only [zero_mul,Rat.cast_zero] using h

/-- Round each rational weighted moment down before adding. Requiring each
left endpoint to exceed X also checks the weight domain for the entire block. -/
def blockEnergyFloor (d : SectionSevenData) (lower : Bool) (start : ℕ) (X w : ℚ) : ℕ → Option ℤ
  | 0 => some 0
  | k+1 => do
    let total ← blockEnergyFloor d lower start X w k
    if X≤cellLeft d lower (start+k) then
      return total+⌊w*cellMoment d lower (start+k)*2^48⌋
    else none

private theorem block_floor_sound {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    (lower : Bool) (start k : ℕ) (X w : ℚ) (hc : start+k≤d.cellCount lower)
    (hw : ∀ x : ℝ, (X:ℝ)≤x → (w:ℝ)≤windowWeight α x) {z : ℤ}
    (check : blockEnergyFloor d lower start X w k=some z) :
    (z:ℝ)/2^48 ≤ ∑ j ∈ Finset.range k, d.cellMass α lower (start+j) := by
  induction k generalizing z with
  | zero =>
    simp [blockEnergyFloor] at check
    simp [← check]
  | succ k ih =>
    cases e : blockEnergyFloor d lower start X w k with
    | none => simp [blockEnergyFloor,e] at check
    | some s =>
      by_cases hleft : X≤cellLeft d lower (start+k)
      · simp [blockEnergyFloor,e,hleft] at check
        subst z
        rw [Finset.sum_range_succ,Int.cast_add,add_div]
        apply add_le_add (ih (by omega) e)
        apply le_trans _ (cell_minorant valid hn adm lower (start+k) (by omega) w
          (fun _ => hw _ (Rat.cast_le.mpr hleft)))
        apply (div_le_iff₀ (by norm_num)).mpr
        have hf := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le (w*cellMoment d lower (start+k)*(2:ℚ)^(48:ℕ)))
        push_cast at hf ⊢
        exact hf
      · simp [blockEnergyFloor,e,hleft] at check

/-- Lower bound for all cells preceding the given endpoint. -/
def EnergyFloorPrefix (d : SectionSevenData) (α : ℝ) (lower : Bool) (stop : ℕ) (z : ℤ) : Prop :=
  (z:ℝ)/2^48 ≤ ∑ i ∈ Finset.range stop, d.cellMass α lower i

theorem energy_floor_zero (d : SectionSevenData) (α : ℝ) (lower : Bool) : EnergyFloorPrefix d α lower 0 0 := by
  simp [EnergyFloorPrefix]

theorem energy_floor_extend {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    {lower : Bool} {a b : ℕ} {z : ℤ} (prev : EnergyFloorPrefix d α lower a z)
    (hab : a≤b) (hb : b≤d.cellCount lower) : EnergyFloorPrefix d α lower b z :=
  prev.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun i hi _ => mass_nonneg valid hn adm lower i ((Finset.mem_range.mp hi).trans_le hb)))

theorem energy_floor_add {d : SectionSevenData} {grid : EnergyGrid} {α : ℝ}
    (valid : GridSupports grid α) (hn : 0<d.modulus) (adm : d.admissible=true)
    {lower : Bool} {prevStop : ℕ} {prevSum : ℤ} (prev : EnergyFloorPrefix d α lower prevStop prevSum)
    (start k : ℕ) (X U V : ℚ) (z : ℤ) (hgap : prevStop ≤ start) (hstop : start+k≤d.cellCount lower)
    (positive : 0<X ∧ 0<U ∧ 0<V)
    (powers : (if 1≤X then U^grid.lowQ ≤ X^grid.lowP else U^grid.highQ ≤ X^grid.highP) ∧ V^4≤X)
    (check : blockEnergyFloor d lower start X (U*V/(U+V)) k=some z) :
    EnergyFloorPrefix d α lower (start+k) (prevSum+z) := by
  have earlier := energy_floor_extend valid hn adm prev hgap (by omega)
  unfold EnergyFloorPrefix at earlier ⊢
  rw [Finset.sum_range_add,Int.cast_add,add_div]
  exact add_le_add earlier (block_floor_sound valid hn adm lower start k X _ hstop
    (fun _ hx => block_weight valid X U V positive powers hx) check)


theorem lower_energy_of_floor {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {α : ℝ} {z : ℤ} (hz : 0≤z) (h : EnergyFloorPrefix d α true (d.cellCount true) z) :
    ((z:ℝ)/2^48)/(d.modulus*(2*3.14160)) ≤ d.lowerEnergy α (1/8) := by
  rw [packed_lowerEnergy_sum d hn adm]
  have hpi : Real.pi ≤ 3.14160 := Real.pi_lt_d20.le.trans (by norm_num)
  have hz' : 0 ≤ (z:ℝ)/2^48 := div_nonneg (by exact_mod_cast hz) (by norm_num)
  exact div_le_div₀ (hz'.trans h) h (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem upper_energy_of_floor {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {α : ℝ} {z : ℤ} (hz : 0≤z) (h : EnergyFloorPrefix d α false (d.cellCount false) z) :
    ((z:ℝ)/2^48)/(2*3.14160) ≤ d.upperEnergy α (1/8) := by
  rw [packed_upperEnergy_sum d hn adm]
  have hpi : Real.pi ≤ 3.14160 := Real.pi_lt_d20.le.trans (by norm_num)
  have hz' : 0 ≤ (z:ℝ)/2^48 := div_nonneg (by exact_mod_cast hz) (by norm_num)
  exact div_le_div₀ (hz'.trans h) h (by positivity) (by linarith)

open Lean Elab Command
declare_syntax_cat energyFloorBlock
syntax "(" num "," num "," num "," num "," num "," num ")" : energyFloorBlock

/-- A row specifies the first cell, length, X in sixteenths, both roots in
ten-thousandths, and the exact sum of rounded minorants in units of 2^-48. -/
elab "check_floor_blocks " result:ident " on " data:ident " with " gridProof:ident admProof:ident
    " lower " flag:term " using " "[" entries:energyFloorBlock,* "]" : command => do
  let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let alpha ← `((1:ℝ)/Real.log (SectionSevenData.modulus $data))
  let mut previous : TSyntax `term ← `(energy_floor_zero $data $alpha $flag)
  let mut stop := 0
  let mut total := 0
  for e in entries.getElems do
    let `(energyFloorBlock| ($start:num,$k:num,$x:num,$u:num,$v:num,$z:num)) := e
      | throwError "invalid lower energy block"
    if start.getNat < stop || k.getNat == 0 then throwError "unordered or empty block"
    stop := start.getNat+k.getNat
    total := total+z.getNat
    let name := mkIdent (result.getId.appendAfter ("_to"++toString stop))
    elabCommand (← `(private theorem $name : EnergyFloorPrefix $data $alpha $flag $(num stop) $(num total) :=
      energy_floor_add $gridProof (by decide) $admProof $previous $start $k ($x/16)
        ($u/10000) ($v/10000) $z (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    previous := name
  elabCommand (← `(theorem $result :
      EnergyFloorPrefix $data $alpha $flag (SectionSevenData.cellCount $data $flag) $(num total) :=
    energy_floor_extend $gridProof (by decide) $admProof $previous (by decide +kernel) le_rfl))

end BandCollapse
