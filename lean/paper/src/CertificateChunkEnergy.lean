import CertificateDyadicEnergy
import Mathlib.Data.Rat.Floor

/-! # Integer evaluation of the dyadic upper-window energy

Use the grid endpoints and the two root-table numerators directly. The
computable bound is identified with the existing rational check. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace BandCollapse

private def integerGridIndex (top : ℤ) (bot : ℕ) : ℕ :=
  let v := (top*4096 / (bot:ℤ)).toNat
  let octave := v.log2-8
  256*octave+((v >>> octave)-256)

private theorem integerGridIndex_eq (top : ℤ) (bot : ℕ) :
    integerGridIndex top bot = energyGridIndex ((top:ℚ)/bot) := by
  let index := fun v : ℕ => 256*(v.log2-8)+((v >>> (v.log2-8))-256)
  apply congrArg index
  apply congrArg Int.toNat
  have e : (top:ℚ)/bot*4096 = ((top*4096:ℤ):ℚ)/bot := by
    rw [Int.cast_mul,Int.cast_ofNat,div_mul_eq_mul_div]
  exact ((congrArg Int.floor e).trans (Rat.floor_intCast_div_natCast _ _)).symm

private def gridWeightWords (g : EnergyGrid) (top : ℤ) (bot : ℕ) : Option (ℕ × ℕ) :=
  let i := integerGridIndex top bot
  if i<7168 ∧ top*4096 ≤ (257+i%256:ℕ)*2^(i/256)*(bot:ℤ) then
    let w := g.roots.word 96 i
    let u := w >>> 48
    let v := w % 2^48
    some (u*v,2^32*(u+v))
  else none

private theorem weight_word_ratio (u v : ℕ) :
    ((u*v:ℕ):ℚ)/((2^32*(u+v):ℕ):ℚ) =
      ((u:ℚ)/2^32)*((v:ℚ)/2^32)/((u:ℚ)/2^32+(v:ℚ)/2^32) := by
  push_cast
  rw [← add_div]
  by_cases h : (u:ℚ)+v = 0
  · simp [h]
  · field_simp [h]; ring

private theorem gridWeightWords_eq (g : EnergyGrid) (top : ℤ) {bot : ℕ} (bp : 0<bot) :
    (gridWeightWords g top bot).map (fun w => (w.1:ℚ)/w.2) = g.endBound ((top:ℚ)/bot) := by
  let i := integerGridIndex top bot
  have idx : energyGridIndex ((top:ℚ)/bot)=i := (integerGridIndex_eq top bot).symm
  have cut : (top:ℚ)/bot ≤ energyGridPoint i ↔ top*4096 ≤ (257+i%256:ℕ)*2^(i/256)*(bot:ℤ) := by
    rw [energyGridPoint,div_le_div_iff₀ (by exact_mod_cast bp) (by norm_num)]
    let K := (257+i%256)*2^(i/256)*bot
    have hc : (((top*4096:ℤ):ℚ) ≤ ((K:ℤ):ℚ)) ↔ top*4096 ≤ (K:ℤ) := Int.cast_le
    simpa only [K,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc
  simp only [gridWeightWords,EnergyGrid.endBound,idx,cut]
  split_ifs
  · simp only [Option.map_some,Option.some.injEq,EnergyGrid.upper,EnergyGrid.rootPair]
    exact weight_word_ratio _ _
  · rfl

private def weightedWordCeil (weight : ℕ × ℕ) (mass : ℤ × ℤ) : ℤ :=
  -((-((weight.1:ℤ)*mass.1*2^48))/((weight.2:ℤ)*mass.2))

private theorem intRatio_ceil (a b : ℤ) (b0 : 0≤b) :
    ⌈(a:ℚ)/b⌉ = -((-a)/b) := by
  lift b to ℕ using b0
  exact Rat.ceil_intCast_div_natCast a b

private theorem weightedWordCeil_eq (p : ℤ) (q : ℕ) (m : ℤ × ℤ) (h : 0 ≤ m.2) :
    -((-(p*m.1*2^48))/((q:ℤ)*m.2)) = ⌈((p:ℚ)/q)*((m.1:ℚ)/m.2)*2^48⌉ := by
  rw [← intRatio_ceil _ _ (mul_nonneg (Int.natCast_nonneg q) h)]
  congr 1
  push_cast
  ring

private def capFromWords (d : SectionSevenData) (g : EnergyGrid) (a b u v : ℤ) : Option ℤ :=
  let bot : ℕ := 2^d.upperNodes.fractionalBits
  let m := ((v-u)^2*(b+a)*(b^2+a^2),4*(b-a)*(bot:ℤ)^2*((2:ℤ)^d.upperValues.fractionalBits)^2)
  (gridWeightWords g ((d.modulus:ℤ)*b) bot).map (fun w => weightedWordCeil w m)

private def fastUpperCap (d : SectionSevenData) (g : EnergyGrid) (i : ℕ) : Option ℤ :=
  capFromWords d g
    (d.upperNodes.numerator i) (d.upperNodes.numerator (i+1))
    (d.upperValues.numerator i) (d.upperValues.numerator (i+1))

private theorem fastUpperCap_eq (d : SectionSevenData) (g : EnergyGrid) (i : ℕ)
    (hi : d.upperNodes.val i ≤ d.upperNodes.val (i+1)) :
    fastUpperCap d g i = upperWordCap d g i := by
  let x := d.upperNodes
  let M := upperMomentWords x d.upperValues i
  let bot := (2:ℕ)^x.fractionalBits
  let top := (d.modulus:ℤ)*x.numerator (i+1)
  have bp : 0<bot := pow_pos (by decide) _
  have h : 0≤M.2 := by
    have hh : x.numerator i ≤ x.numerator (i+1) := by
      apply (Int.cast_le (R:=ℚ)).mp
      exact (div_le_div_iff_of_pos_right (pow_pos (by norm_num : (0:ℚ)<2) _)).mp hi
    dsimp only [M,upperMomentWords]
    positivity
  have val : (d.modulus:ℚ)*x.val (i+1)=(top:ℚ)/bot := by
    dsimp [top,bot,SampleVector.val]
    push_cast
    ring
  have eq := gridWeightWords_eq g top bp
  rw [← val] at eq
  have repr : fastUpperCap d g i = (gridWeightWords g top bot).map (fun w => weightedWordCeil w M) := by
    simp only [fastUpperCap,capFromWords,M,upperMomentWords,top,bot,x,Nat.cast_pow,Nat.cast_ofNat]
  rw [repr]
  change _ = (do let w ← g.endBound ((d.modulus:ℚ)*x.val (i+1)); pure (-((-(w.num*M.1*2^48))/((w.den:ℤ)*M.2))))
  rw [← eq]
  cases res : gridWeightWords g top bot with
  | none => rfl
  | some w =>
    let W : ℚ := (w.1:ℚ)/w.2
    change some (weightedWordCeil w M) = some (-((-(W.num*M.1*2^48))/((W.den:ℤ)*M.2)))
    congr 1
    rw [weightedWordCeil,weightedWordCeil_eq _ _ _ h,weightedWordCeil_eq _ _ _ h,Rat.num_div_den]
    simp only [Int.cast_natCast,W]

/-- A maximal run inside one leaf, clipped by the requested length. -/
private structure WordSlice where
  node : SampleTree
  first : ℕ
  size : ℕ

private def leafRun : SampleTree → ℕ → ℕ → WordSlice
  | t@(.leaf ..), i, n | t@(.progression ..), i, n => ⟨t,i,n⟩
  | .branch k l r, i, n =>
    if i<k then leafRun l i (min n (k-i)) else leafRun r (i-k) n

private def foldCaps (f : ℕ → Option ℤ) : ℕ → Option ℤ
  | 0 => some 0
  | n+1 => do return (← foldCaps f n)+(← f n)

private def sliceNumerator (v : SampleVector) (s : WordSlice) (i : ℕ) : ℤ :=
  (s.node.word v.bits (s.first+i):ℤ)-(2:ℤ)^(v.bits-1)

private def sliceCap (d : SectionSevenData) (g : EnergyGrid) (xs vs : WordSlice) (i : ℕ) : Option ℤ :=
  let x := sliceNumerator d.upperNodes xs
  let v := sliceNumerator d.upperValues vs
  capFromWords d g (x i) (x (i+1)) (v i) (v (i+1))

/-- The fuel bounds the number of leaf runs, including cells that straddle
a leaf boundary. It never changes the computed integer or its scale. -/
private def scanLeaves (d : SectionSevenData) (g : EnergyGrid) : ℕ → ℕ → ℕ → Option ℤ
  | _, 0, _ => some 0
  | _, _+1, 0 => none
  | start, left+1, fuel+1 => do
    let xs := leafRun d.upperNodes.data start (left+2)
    let vs := leafRun d.upperValues.data start (left+2)
    match min xs.size vs.size - 1 with
    | 0 => return (← fastUpperCap d g start)+(← scanLeaves d g (start+1) left fuel)
    | n+1 => return (← foldCaps (sliceCap d g xs vs) (n+1))+(← scanLeaves d g (start+(n+1)) (left-n) fuel)
termination_by structural _ _ fuel => fuel

private theorem leafRun_size (t : SampleTree) (i n : ℕ) : (leafRun t i n).size ≤ n := by
  induction t generalizing i n with
  | leaf | progression => exact le_rfl
  | branch k l r hl hr =>
    by_cases e : i<k
    · simpa [leafRun,e] using (hl i (min n (k-i))).trans (min_le_left ..)
    · simpa [leafRun,e] using hr (i-k) n

private theorem leafRun_word (t : SampleTree) (bits i n j : ℕ)
    (hj : j < (leafRun t i n).size) :
    (leafRun t i n).node.word bits ((leafRun t i n).first+j) = t.word bits (i+j) := by
  induction t generalizing i n with
  | leaf | progression => rfl
  | branch k l r hl hr =>
    by_cases e : i<k
    · simp [leafRun,e] at hj ⊢
      have small := hj.trans_le ((leafRun_size l i (min n (k-i))).trans (min_le_right ..))
      have side : i+j<k := by omega
      simpa [SampleTree.word,side] using hl i (min n (k-i)) hj
    · simp [leafRun,e] at hj ⊢
      have side : ¬i+j<k := by omega
      simpa [SampleTree.word,side,show i+j-k=i-k+j by omega] using hr (i-k) n hj

private theorem sliceNumerator_eq (v : SampleVector) (i n j : ℕ) (hj : j < (leafRun v.data i n).size) :
    sliceNumerator v (leafRun v.data i n) j = v.numerator (i+j) := by
  simp only [sliceNumerator, SampleVector.numerator, leafRun_word _ _ _ _ _ hj]

private theorem foldCaps_congr {f g : ℕ → Option ℤ} (n : ℕ) (eq : ∀ i<n, f i=g i) :
    foldCaps f n=foldCaps g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [foldCaps,ih (fun i h => eq i (by omega)),eq n (by omega)]

private theorem foldCaps_add (f : ℕ → Option ℤ) (k m : ℕ) :
    foldCaps f (k+m) = (do return (← foldCaps f k)+(← foldCaps (fun j => f (k+j)) m)) := by
  induction m with
  | zero => cases foldCaps f k <;> simp [foldCaps]
  | succ m ih =>
    simp only [foldCaps]
    cases e : foldCaps f k <;> cases b : foldCaps (fun j => f (k+j)) m <;> cases f (k+m) <;> simp [ih,e,b,add_assoc]


private theorem sliceCap_eq (d : SectionSevenData) (g : EnergyGrid) (start lim j : ℕ)
    (hx : j+1 < (leafRun d.upperNodes.data start lim).size)
    (hv : j+1 < (leafRun d.upperValues.data start lim).size) :
    sliceCap d g (leafRun d.upperNodes.data start lim) (leafRun d.upperValues.data start lim) j =
      fastUpperCap d g (start+j) := by
  have hx₀ : j < (leafRun d.upperNodes.data start lim).size := by omega
  have hv₀ : j < (leafRun d.upperValues.data start lim).size := by omega
  simp only [sliceCap,sliceNumerator_eq _ _ _ _ hx,sliceNumerator_eq _ _ _ _ hv,
    sliceNumerator_eq _ _ _ _ hx₀,sliceNumerator_eq _ _ _ _ hv₀,capFromWords,fastUpperCap,Nat.add_assoc]

private theorem foldCaps_one (f : ℕ → Option ℤ) : foldCaps f 1=f 0 := by
  cases e : f 0 <;> simp [foldCaps,e]

private theorem scanLeaves_eq (d : SectionSevenData) (g : EnergyGrid) (fuel : ℕ) :
    ∀ start count : ℕ, count ≤ fuel →
      scanLeaves d g start count fuel = foldCaps (fun k => fastUpperCap d g (start+k)) count := by
  induction fuel with
  | zero =>
    intro start count h
    have hc : count=0 := by omega
    subst count
    rw [scanLeaves,foldCaps]
  | succ fuel ih =>
    intro start count h
    cases count with
    | zero => rw [scanLeaves,foldCaps]
    | succ left =>
      let xs := leafRun d.upperNodes.data start (left+2)
      let vs := leafRun d.upperValues.data start (left+2)
      let n := min xs.size vs.size - 1
      have nb : n ≤ left+1 := by
        have h := (min_le_left xs.size vs.size).trans (leafRun_size d.upperNodes.data start (left+2))
        dsimp only [n]; omega
      rw [scanLeaves]
      change (match n with | 0 => _ | k+1 => _)=_
      cases en : n with
      | zero =>
        have decomp := foldCaps_add (fun j => fastUpperCap d g (start+j)) 1 left
        rw [foldCaps_one] at decomp
        simp only [ih _ _ (by omega : left≤fuel)]
        simpa only [Nat.add_assoc, Nat.add_comm 1 left,Nat.add_zero] using decomp.symm
      | succ k =>
        have head : foldCaps (sliceCap d g xs vs) (k+1)=foldCaps (fun j => fastUpperCap d g (start+j)) (k+1) := by
          apply foldCaps_congr
          intro j hj
          apply sliceCap_eq
          · change j+1<xs.size
            have := min_le_left xs.size vs.size
            dsimp only [n] at en; omega
          · change j+1<vs.size
            have := min_le_right xs.size vs.size
            dsimp only [n] at en; omega
        dsimp only [xs,vs] at head
        have decomp := foldCaps_add (fun j => fastUpperCap d g (start+j)) (k+1) (left-k)
        have split : k+1+(left-k)=left+1 := by omega
        rw [split] at decomp
        simp only [head,ih _ _ (by omega : left-k≤fuel)]
        simpa only [Nat.add_assoc] using decomp.symm



/-- Check a consecutive block using local runs in the two packed trees. -/
def checkedUpperMass (d : SectionSevenData) (g : EnergyGrid) (start count : ℕ) : Option ℤ :=
  scanLeaves d g start count count

/-- The local integer computation certifies an upper bound for the actual
integral on the supplied block. All inputs are the original nodal words. -/
theorem check_upper_mass_on_leaves {d : SectionSevenData} {g : EnergyGrid} {α : ℝ}
    (valid : GridSupports g α) (hn : 0 < d.modulus) (adm : d.admissible = true)
    (start count : ℕ) (cap : ℤ) (hc : start+count ≤ d.cellCount false)
    (test : (checkedUpperMass d g start count).any (fun z => decide (z ≤ cap)) = true) :
    EnergySumBound d α false start count cap := by
  apply check_upper_word_sum valid hn adm start count cap hc
  have order := adm
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at order
  have mono := (sampleVector_strictMono order.1.2).monotoneOn
  have eq (k : ℕ) (endpt : start+k ≤ d.upperNodes.lastIndex) :
      foldCaps (fun j => fastUpperCap d g (start+j)) k = upperWordSum d g start k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have b : start+k+1 ≤ d.upperNodes.lastIndex := endpt
      have a : start+k ≤ d.upperNodes.lastIndex := by omega
      simp only [foldCaps,upperWordSum,ih a,fastUpperCap_eq d g _ (mono a b (by omega))]
  simpa only [checkedUpperMass,scanLeaves_eq d g count start count le_rfl,eq count hc] using test

end BandCollapse
