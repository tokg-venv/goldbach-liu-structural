import CertificatePrimeWeights

/-! # Enclosures of complete positive and negative lattice shift sums -/
set_option autoImplicit false
namespace BandCollapse
open ArithmeticFunction

private theorem weight_base_pos (w : WeightWitness) {m : ℕ} (hm : w.valid m=true) :
    0<w.base := by
  unfold WeightWitness.base
  split_ifs with h
  · decide
  · simp only [WeightWitness.valid,ite_eq_right h,Bool.and_eq_true] at hm
    exact (windowPrime_sound hm.1).pos

/-- The grid is common to all terms, so rounding here bounds the sizes
of denominators during summation. -/
def shiftAtomInterval (d : SectionSevenData) (m n : ℕ) (a b : WeightWitness) : ℚ × ℚ :=
  if a.exponent=0 ∨ b.exponent=0 then (0,0)
  else
    let v := latticeAtomBand d m n a.base b.base a.base.log2 b.base.log2 14 (10^10)
    ((⌊v.1*10^10⌋:ℚ)/10^10,(⌈v.2*10^10⌉:ℚ)/10^10)

theorem shiftAtomInterval_sound (d : SectionSevenData) (hN : 0<d.modulus) (m n : ℕ)
    (a b : WeightWitness) (ha : a.valid m=true) (hb : b.valid n=true) :
    let v := shiftAtomInterval d m n a b
    packedArithmeticAtom d m n ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  have hma := weight_eq_log_base a m ha
  have hnb := weight_eq_log_base b n hb
  unfold shiftAtomInterval
  split_ifs with h
  · rcases h with h|h
    · simp [WeightWitness.base,h] at hma
      simp [packedArithmeticAtom,hma]
    · simp [WeightWitness.base,h] at hnb
      simp [packedArithmeticAtom,hnb]
  · let band := latticeAtomBand d m n a.base b.base a.base.log2 b.base.log2 14 (10^10)
    have result := latticeAtomBand_sound d m n a.base b.base a.base.log2 b.base.log2 14 (10^10)
      hN (by decide) (Nat.log2_self_le (weight_base_pos a ha).ne')
      (Nat.log2_self_le (weight_base_pos b hb).ne') hma hnb
    have lo : (⌊band.1*10^10⌋:ℚ)/10^10 ≤ band.1 :=
      (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)
    have hi : band.2 ≤ (⌈band.2*10^10⌉:ℚ)/10^10 :=
      (le_div_iff₀ (by norm_num)).mpr (Int.le_ceil _)
    exact ⟨(Rat.cast_le.mpr lo).trans result.1,result.2.trans (Rat.cast_le.mpr hi)⟩

/-- Case k checks the weight at index idx k. A row starts at k=1. -/
def shiftWeightsValid (idx : ℕ → ℕ) (w : ℕ → WeightWitness) : ℕ → Bool
  | 0 => true
  | k+1 => shiftWeightsValid idx w k && (w (k+1)).valid (idx (k+1))

/-- idx k is m+kN or kN-m for a physical row. -/
def shiftInterval (d : SectionSevenData) (m : ℕ) (a : WeightWitness)
    (idx : ℕ → ℕ) (w : ℕ → WeightWitness) : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | k+1 =>
    let v := shiftInterval d m a idx w k
    let u := shiftAtomInterval d m (idx (k+1)) a (w (k+1))
    (v.1+u.1,v.2+u.2)

theorem shiftInterval_sound (d : SectionSevenData) (hN : 0<d.modulus) (m : ℕ)
    (a : WeightWitness) (ha : a.valid m=true) (idx : ℕ → ℕ) (w : ℕ → WeightWitness) (k : ℕ)
    (valid : shiftWeightsValid idx w k=true) :
    let v := shiftInterval d m a idx w k
    (∑ i ∈ Finset.Icc 1 k, packedArithmeticAtom d m (idx i)) ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  induction k with
  | zero => simp [shiftInterval]
  | succ k ih =>
    obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨hl,hr⟩ := ih hv
    have ht := shiftAtomInterval_sound d hN m (idx (k+1)) a (w (k+1)) ha hw
    rw [Finset.sum_Icc_succ_top (by omega : 1≤k+1)]
    simpa only [shiftInterval,Rat.cast_add,Set.mem_Icc] using And.intro (add_le_add hl ht.1) (add_le_add hr ht.2)
/-- The normalized row in the double-shift formula for lambdaSum. -/
noncomputable def packedArithmeticRow (d : SectionSevenData) (m lp lm : ℕ) : ℝ :=
  ((∑ k ∈ Finset.Icc 1 lp, packedArithmeticAtom d m (m+k*d.modulus))-
    (∑ k ∈ Finset.Icc 1 lm, packedArithmeticAtom d m (k*d.modulus-m)))/d.modulus

theorem packed_lambdaSum_eq_rows (d : SectionSevenData) (M lp lm : ℕ)
    (hN : 0<d.modulus) (valid : d.admissible=true) :
    lambdaSum d.modulus M lp lm
      (fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u))
      (fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u) =
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime d.modulus), packedArithmeticRow d m lp lm := by
  rw [packed_lambdaSum_eq d M lp lm hN valid]
  simp only [packedArithmeticRow,div_eq_inv_mul,mul_one,Finset.mul_sum]

/-- A scaled row stays between the two supplied rational endpoints when
both complete shift sums pass the integer tests. -/
theorem check_arithmetic_row (d : SectionSevenData) (m lp lm : ℕ) (lo hi : ℚ)
    (hN : 0<d.modulus) (hm : (windowWeightWitness m).valid m=true)
    (hp : shiftWeightsValid (fun k => m+k*d.modulus)
      (fun k => windowWeightWitness (m+k*d.modulus)) lp=true)
    (hn : shiftWeightsValid (fun k => k*d.modulus-m)
      (fun k => windowWeightWitness (k*d.modulus-m)) lm=true)
    (test : let p := shiftInterval d m (windowWeightWitness m) (fun k => m+k*d.modulus)
                (fun k => windowWeightWitness (m+k*d.modulus)) lp
            let n := shiftInterval d m (windowWeightWitness m) (fun k => k*d.modulus-m)
                (fun k => windowWeightWitness (k*d.modulus-m)) lm
            lo*d.modulus ≤ p.1-n.2 ∧ p.2-n.1 ≤ hi*d.modulus) :
    packedArithmeticRow d m lp lm ∈ Set.Icc (lo:ℝ) (hi:ℝ) := by
  have pp := shiftInterval_sound d hN m _ hm _ _ lp hp
  have nn := shiftInterval_sound d hN m _ hm _ _ lm hn
  have left := (Rat.cast_le (K := ℝ)).mpr test.1
  have right := (Rat.cast_le (K := ℝ)).mpr test.2
  push_cast at left right
  have hn' : 0<(d.modulus:ℝ) := by exact_mod_cast hN
  exact ⟨(le_div_iff₀ hn').mpr (left.trans (sub_le_sub pp.1 nn.2)),
    (div_le_iff₀ hn').mpr ((sub_le_sub pp.2 nn.1).trans right)⟩

end BandCollapse
