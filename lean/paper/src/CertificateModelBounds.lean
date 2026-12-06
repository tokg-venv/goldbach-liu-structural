import CertificateModelShifts

/-! # Signed model sum from certified shift integrals -/
set_option autoImplicit false
namespace BandCollapse

/-- Finite rational factor multiplying the common constant 2 C₂. -/
def modelFactor (n : ℕ) : ℚ :=
  ∏ p ∈ n.primeFactors.filter (·≠2), ((p:ℚ)-1)/((p:ℚ)-2)

private theorem modelFactor_spec (n : ℕ) :
    singularSeries n = 2*twinPrimeConstant*(modelFactor n:ℝ) := by
  simp only [singularSeries,modelFactor,Rat.cast_prod,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat]

private theorem modelFactor_nonneg (n : ℕ) : 0 ≤ (modelFactor n:ℝ) := by
  have h := (singularSeries_pos' (N:=n)).le
  rw [modelFactor_spec] at h
  exact nonneg_of_mul_nonneg_right h (by linarith [twin_constant_certificate.1])

/-- The rational bound z/2^48 is rounded after multiplication by the positive
finite factors. Sign is retained throughout the sum. -/
def modelContributionCap (d : SectionSevenData) (parts k : ℕ) : Option ℤ := do
  let v ← modelShiftCap d parts k parts
  return ⌈modelFactor (k*d.modulus) * v⌉

def ModelBlockBound (d : SectionSevenData) (start count : ℕ) (cap : ℤ) : Prop :=
  (∑ j ∈ Finset.range count, (modelFactor ((start+j)*d.modulus):ℝ)*d.modelShift (start+j)) ≤
    (cap:ℝ)/2^48

theorem check_model_shift {d : SectionSevenData} (hn : 0<d.modulus) (valid : d.admissible=true)
    (parts k : ℕ) (hparts : 0<parts) (cap : ℤ)
    (test : (modelContributionCap d parts k).any (fun c => decide (c≤cap))=true) :
    ModelBlockBound d k 1 cap := by
  cases h : modelShiftCap d parts k parts with
  | none => simp [modelContributionCap,h] at test
  | some z =>
    simp [modelContributionCap,h] at test
    have hz := modelShiftCap_sound hn valid hparts h
    have rounded := (Int.ceil_le.mp test : modelFactor (k*d.modulus)*(z:ℚ) ≤ (cap:ℚ))
    have bound := (Rat.cast_le (K:=ℝ)).mpr rounded
    push_cast at bound
    simp only [ModelBlockBound,Finset.sum_range_one,Nat.add_zero]
    exact (mul_le_mul_of_nonneg_left hz (modelFactor_nonneg _)).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right bound (by positivity))

theorem join_model_blocks {d : SectionSevenData} {start a b : ℕ} {l r : ℤ}
    (hl : ModelBlockBound d start a l) (hr : ModelBlockBound d (start+a) b r) :
    ModelBlockBound d start (a+b) (l+r) := by
  unfold ModelBlockBound
  rw [Finset.sum_range_add,Int.cast_add,add_div]
  simp only [← Nat.add_assoc]
  exact add_le_add hl hr

/-- Fold the rational Euler products back into the original real model sum,
including the common positive twin-prime constant. -/
theorem packed_model_bound {d : SectionSevenData} {K : ℕ} (lim : (windowShiftLimits d).2.2=K)
    {c : ℤ} (bound : ModelBlockBound d 1 K c) :
    d.model ≤ 2*twinPrimeConstant*((c:ℝ)/2^48) := by
  have ceil_cast (q : ℚ) : ⌈(q:ℝ)⌉₊=⌈q⌉₊ :=
    Nat.ceil_congr fun n => by exact_mod_cast (Iff.rfl : q≤(n:ℚ) ↔ _)
  have kr : ⌈(d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus+
        (d.upperNodes.val d.upperNodes.lastIndex:ℝ)⌉₊-1=K := by
    rw [← lim]
    unfold windowShiftLimits
    dsimp only
    rw [← ceil_cast]
    push_cast
    rfl
  unfold SectionSevenData.model modelSum
  dsimp only
  rw [kr]
  simp_rw [modelFactor_spec, mul_assoc (2*twinPrimeConstant)]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by linarith [twin_constant_certificate.1])
  change (∑ j ∈ Finset.Icc 1 K, (modelFactor (j*d.modulus):ℝ)*d.modelShift j) ≤ _
  have sums (n : ℕ) : (∑ j ∈ Finset.Icc 1 n, (modelFactor (j*d.modulus):ℝ)*d.modelShift j) =
      ∑ j ∈ Finset.range n, (modelFactor ((1+j)*d.modulus):ℝ)*d.modelShift (1+j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1),Finset.sum_range_succ,ih,Nat.add_comm 1 n]
  rw [sums K]
  exact bound

end BandCollapse
