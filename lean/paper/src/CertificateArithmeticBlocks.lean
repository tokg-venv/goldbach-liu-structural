import CertificateShiftRows

/-! # Finite blocks of consecutive rows of the exact Section 7 sum -/
set_option autoImplicit false
namespace BandCollapse
open ArithmeticFunction

noncomputable def coprimeRow (d : SectionSevenData) (m lp lm : ℕ) : ℝ :=
  if m.Coprime d.modulus then packedArithmeticRow d m lp lm else 0

theorem packed_lambdaSum_eq_range (d : SectionSevenData) (M lp lm : ℕ)
    (hN : 0<d.modulus) (valid : d.admissible=true) :
    lambdaSum d.modulus M lp lm
      (fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u))
      (fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u) =
      ∑ k ∈ Finset.range M, coprimeRow d (1+k) lp lm := by
  rw [packed_lambdaSum_eq_rows d M lp lm hN valid,Finset.sum_filter]
  change (∑ k ∈ Finset.Icc 1 M, coprimeRow d k lp lm) = _
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega : 1≤M+1),Finset.sum_range_succ,ih,Nat.add_comm 1 M]

/-- A row outside the coprime support or with vanishing lower weight
needs no inspection of the upper shifts. -/
def certifyRow (d : SectionSevenData) (m lp lm : ℕ) : Option (ℚ × ℚ) := do
  if ¬m.Coprime d.modulus then return (0,0)
  let a := windowWeightWitness m
  guard (a.valid m)
  if a.exponent=0 then return (0,0)
  let pos := fun k => m+k*d.modulus
  let neg := fun k => k*d.modulus-m
  let wp := fun k => windowWeightWitness (pos k)
  let wn := fun k => windowWeightWitness (neg k)
  guard (shiftWeightsValid pos wp lp && shiftWeightsValid neg wn lm)
  let p := shiftInterval d m a pos wp lp
  let n := shiftInterval d m a neg wn lm
  return ((p.1-n.2)/d.modulus,(p.2-n.1)/d.modulus)

private theorem packedArithmeticRow_zero (d : SectionSevenData) (m lp lm : ℕ) (h : vonMangoldt m=0) :
    packedArithmeticRow d m lp lm=0 := by
  simp [packedArithmeticRow,packedArithmeticAtom,h]

theorem certifyRow_sound (d : SectionSevenData) (hN : 0<d.modulus) (m lp lm : ℕ) {v : ℚ × ℚ}
    (h : certifyRow d m lp lm=some v) :
    coprimeRow d m lp lm ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  by_cases hc : m.Coprime d.modulus
  · rw [coprimeRow,ite_eq_left hc]
    simp only [certifyRow,ite_eq_right (not_not_intro hc)] at h
    by_cases ha : (windowWeightWitness m).valid m=true
    · by_cases hz : (windowWeightWitness m).exponent=0
      · have hm := weight_eq_log_base (windowWeightWitness m) m ha
        simp [WeightWitness.base,hz] at hm
        simp [ha,hz] at h
        subst v
        simp [packedArithmeticRow_zero d m lp lm hm]
      · let pos := fun k => m+k*d.modulus
        let neg := fun k => k*d.modulus-m
        let wp := fun k => windowWeightWitness (pos k)
        let wn := fun k => windowWeightWitness (neg k)
        by_cases hp : shiftWeightsValid pos wp lp=true
        · by_cases hn : shiftWeightsValid neg wn lm=true
          · dsimp [pos,neg,wp,wn] at hp hn
            simp [ha,hz,hp,hn] at h
            subst v
            apply check_arithmetic_row d m lp lm _ _ hN ha hp hn
            dsimp only
            have H : (d.modulus:ℚ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
            simp [div_mul_cancel₀ _ H]
          · simp [ha,hz,show shiftWeightsValid neg wn lm=false by simpa using hn,neg,wn] at h
        · simp [ha,hz,show shiftWeightsValid pos wp lp=false by simpa using hp,pos,wp] at h
    · simp [ha] at h
  · simp [certifyRow,hc] at h
    subst v
    simp [coprimeRow,hc]

/-- Add successive verified row intervals. A malformed witness anywhere in
the block rejects the block. -/
def certifyBlock (d : SectionSevenData) (lp lm start : ℕ) : ℕ → Option (ℚ × ℚ)
  | 0 => some (0,0)
  | k+1 => do
    let p ← certifyBlock d lp lm start k
    let q ← certifyRow d (start+k) lp lm
    return (p.1+q.1,p.2+q.2)

theorem certifyBlock_sound (d : SectionSevenData) (hN : 0<d.modulus) (lp lm start count : ℕ)
    {v : ℚ × ℚ} (h : certifyBlock d lp lm start count=some v) :
    (∑ k ∈ Finset.range count, coprimeRow d (start+k) lp lm) ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  induction count generalizing v with
  | zero =>
    simp [certifyBlock] at h
    subst v
    simp
  | succ k ih =>
    cases hp : certifyBlock d lp lm start k with
    | none => simp [certifyBlock,hp] at h
    | some p =>
      cases hq : certifyRow d (start+k) lp lm with
      | none => simp [certifyBlock,hp,hq] at h
      | some q =>
        simp [certifyBlock,hp,hq] at h
        subst v
        rw [Finset.sum_range_succ]
        have r := certifyRow_sound d hN (start+k) lp lm hq
        simpa only [Rat.cast_add,Set.mem_Icc] using And.intro
          (add_le_add (ih hp).1 r.1) (add_le_add (ih hp).2 r.2)

/-- Check outward-rounded decimal endpoints for a consecutive block. -/
theorem check_arithmetic_block (d : SectionSevenData) (hN : 0<d.modulus) (lp lm start count : ℕ)
    (lo hi : ℚ) (check : (certifyBlock d lp lm start count).any
      (fun v => decide (lo ≤ v.1 ∧ v.2 ≤ hi)) = true) :
    (∑ k ∈ Finset.range count, coprimeRow d (start+k) lp lm) ∈ Set.Icc (lo:ℝ) (hi:ℝ) := by
  cases e : certifyBlock d lp lm start count with
  | none => simp [e] at check
  | some v =>
    simp [e] at check
    have h := certifyBlock_sound d hN lp lm start count e
    exact ⟨(Rat.cast_le.mpr check.1).trans h.1,h.2.trans (Rat.cast_le.mpr check.2)⟩

/-- Consecutive blocks can be checked independently and their enclosures
added without reducing the lattice data a second time. -/
theorem join_arithmetic_blocks (d : SectionSevenData) (lp lm start left right : ℕ)
    {a b c e : ℚ}
    (hl : (∑ k ∈ Finset.range left, coprimeRow d (start+k) lp lm) ∈ Set.Icc (a:ℝ) (b:ℝ))
    (hr : (∑ k ∈ Finset.range right, coprimeRow d (start+left+k) lp lm) ∈ Set.Icc (c:ℝ) (e:ℝ)) :
    (∑ k ∈ Finset.range (left+right), coprimeRow d (start+k) lp lm) ∈ Set.Icc ((a+c:ℚ):ℝ) ((b+e:ℚ):ℝ) := by
  rw [Finset.sum_range_add]
  simp only [← Nat.add_assoc,Rat.cast_add,Set.mem_Icc]
  exact ⟨add_le_add hl.1 hr.1,add_le_add hl.2 hr.2⟩

end BandCollapse
