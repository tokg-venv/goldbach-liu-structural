import CertificateIntegerSegments

/-! # The integer antiderivative on an actual branch of the archived model -/
set_option autoImplicit false
namespace BandCollapse
open MeasureTheory

def modelBase (d : SectionSevenData) (bits : ℕ) : ℕ := d.modulus*2^bits

def modelWordsFit (d : SectionSevenData) (bits : ℕ) : Prop :=
  d.lowerNodes.fractionalBits≤bits ∧ d.lowerValues.fractionalBits≤bits ∧
  d.upperNodes.fractionalBits≤bits ∧ d.upperValues.fractionalBits≤bits

instance (d : SectionSevenData) (bits : ℕ) : Decidable (modelWordsFit d bits) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def integerSegmentContains (x : SampleVector) (N bits i : ℕ) (m c : ℤ) (a b : ℕ) : Bool :=
  let left := modelDyadicWord x bits i
  let right := modelDyadicWord x bits (i+1)
  let B := N*2^bits
  let u := m*a+c*B
  let v := m*b+c*B
  decide (i<x.lastIndex ∧ left<right ∧ (N:ℤ)*left ≤ min u v ∧ max u v ≤ (N:ℤ)*right)

theorem integerSegmentContains_sound (x : SampleVector) {N bits i : ℕ} (hN : 0<N)
    (fit : x.fractionalBits≤bits) {m c : ℤ} {a b : ℕ} (check : integerSegmentContains x N bits i m c a b=true) :
    let B := N*2^bits
    modelDyadicWord x bits i < modelDyadicWord x bits (i+1) ∧
      onSegment x i ((m:ℚ)*((a:ℚ)/B)+c) ((m:ℚ)*((b:ℚ)/B)+c) := by
  let B := N*2^bits
  have pos : (0:ℚ)<B := by dsimp [B]; positivity
  have coord (j) : x.val j = (((N:ℤ)*modelDyadicWord x bits j:ℤ):ℚ)/B := by
    rw [modelDyadicWord_exact x fit j]
    dsimp [B]
    push_cast
    field_simp
  have phys (z : ℕ) : (m:ℚ)*((z:ℚ)/B)+c = ((m*z+c*B:ℤ):ℚ)/B := by
    push_cast
    field_simp
  obtain ⟨hi,ord,lb,ub⟩ := of_decide_eq_true check
  refine ⟨ord,hi,le_min ?_ ?_,max_le ?_ ?_⟩
  all_goals rw [coord,phys,div_le_div_iff_of_pos_right pos]
  · exact_mod_cast lb.trans (min_le_left _ _)
  · exact_mod_cast lb.trans (min_le_right _ _)
  · exact_mod_cast (le_max_left _ _).trans ub
  · exact_mod_cast (le_max_right _ _).trans ub

def modelIntegerSlope (d : SectionSevenData) (plus : Bool) : ℤ :=
  if plus then (d.modulus:ℤ) else -(d.modulus:ℤ)

/-- Both mesh indices, the interval orientation and the two positive denominators
are checked before the integer result is returned. -/
def integerBranchInterval (d : SectionSevenData) (bits k : ℕ) (plus : Bool) (i j a b R unit : ℕ) :
    Option (ℤ × ℤ) := do
  let m := modelIntegerSlope d plus
  let c := -(m*k)
  let f := integerWindowSegment d.lowerNodes d.lowerValues d.modulus bits i m c
  let g := integerWindowSegment d.upperNodes d.upperValues d.modulus bits j 1 0
  if 0<a ∧ a≤b ∧ (integerSegmentContains d.lowerNodes d.modulus bits i m c a b &&
      integerSegmentContains d.upperNodes d.modulus bits j 1 0 a b)=true then
    some (integerModelCell f g (modelBase d bits) R unit a b)
  else none

theorem integerBranchInterval_sound {d : SectionSevenData} (hN : 0<d.modulus) (valid : d.admissible=true)
    {bits k : ℕ} (fit : modelWordsFit d bits) {plus : Bool} {i j a b R unit : ℕ}
    (hR : 0<R) (hU : 0<unit) {band : ℤ × ℤ}
    (check : integerBranchInterval d bits k plus i j a b R unit=some band) :
    let B := modelBase d bits
    (∫ y in Set.Icc ((a:ℝ)/B) ((b:ℝ)/B), modelBranch d k plus y) ∈
      Set.Icc ((band.1:ℝ)/unit) ((band.2:ℝ)/unit) := by
  let B := modelBase d bits
  let m := modelIntegerSlope d plus
  let c := -(m*k)
  let f := integerWindowSegment d.lowerNodes d.lowerValues d.modulus bits i m c
  let g := integerWindowSegment d.upperNodes d.upperValues d.modulus bits j 1 0
  unfold integerBranchInterval at check
  dsimp only at check
  split at check
  next h =>
    obtain ⟨ha,hab,inside⟩ := h
    have ab := And.intro ha hab
    obtain rfl := Option.some.inj check
    have hB : 0<B := by dsimp [B,modelBase]; positivity
    have hBQ : (0:ℚ)<B := by exact_mod_cast hB
    obtain ⟨hl,segL⟩ := integerSegmentContains_sound d.lowerNodes hN fit.1 (Bool.and_eq_true_iff.mp inside).1
    obtain ⟨hu,segU⟩ := integerSegmentContains_sound d.upperNodes hN fit.2.2.1 (Bool.and_eq_true_iff.mp inside).2
    obtain ⟨fd,f₀,f₁⟩ := integerWindowSegment_spec d.lowerNodes d.lowerValues hN fit.1 fit.2.1 i m c hl
    obtain ⟨gd,g₀,g₁⟩ := integerWindowSegment_spec d.upperNodes d.upperValues hN fit.2.2.1 fit.2.2.2 j 1 0 hu
    have sm : shiftSlope d plus = (m:ℚ) := by cases plus <;> simp [shiftSlope,m,modelIntegerSlope]
    have src := modelBranch_cell_integral valid k plus i j (a:=(a:ℚ)/B) (b:=(b:ℚ)/B)
      (div_pos (by exact_mod_cast ab.1) hBQ) ((div_le_div_iff_of_pos_right hBQ).2 (by exact_mod_cast ab.2))
      (by simpa only [sm,sub_eq_add_neg,B,modelBase,c,Int.cast_neg,Int.cast_mul,Int.cast_natCast] using segL)
      (by simpa only [Int.cast_one,Int.cast_zero,one_mul,add_zero,B,modelBase] using segU)
    simp only [sm,Rat.cast_div,Rat.cast_natCast] at src
    have co : -((m:ℚ)*k) = (c:ℚ) := by dsimp [c]; push_cast; rfl
    rw [co] at src
    simp only [Int.cast_one,Int.cast_zero] at g₀ g₁
    rw [f₀,f₁,g₀,g₁] at src
    push_cast at src
    dsimp only
    rw [src]
    simpa only [f,g,B,modelBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using integerModelCell_sound f g hB hR hU fd gd a b
  next => simp at check

end BandCollapse
