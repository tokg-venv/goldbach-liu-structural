import CertificateIntegerPrimitive

/-! # Connect integer affine coefficients to the original packed window segments -/
set_option autoImplicit false
namespace BandCollapse

/-- An exact signed word on a common dyadic scale. -/
def modelDyadicWord (x : SampleVector) (bits i : ℕ) : ℤ :=
  x.numerator i * (2:ℤ)^(bits-x.fractionalBits)

theorem modelDyadicWord_exact (x : SampleVector) {bits : ℕ} (fit : x.fractionalBits ≤ bits) (i : ℕ) :
    x.val i = (modelDyadicWord x bits i:ℚ)/((2:ℕ)^bits:ℕ) := by
  have e : (2:ℚ)^bits = 2^x.fractionalBits * 2^(bits-x.fractionalBits) := by
    rw [←pow_add,Nat.add_sub_of_le fit]
  simp only [SampleVector.val,modelDyadicWord,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,e]
  field_simp

/-- The segment through consecutive packed nodes after the change y ↦ m y+b.
The independent coefficient of y is stored relative to the denominator N·2^bits. -/
def integerWindowSegment (x v : SampleVector) (N bits i : ℕ) (m b : ℤ) : IntegerModelAffine :=
  let X := modelDyadicWord x bits i
  let dX := modelDyadicWord x bits (i+1)-X
  let Y := modelDyadicWord v bits i
  let dY := modelDyadicWord v bits (i+1)-Y
  ⟨(N:ℤ)*(Y*dX+dY*((2:ℤ)^bits*b-X)),dY*m,((N:ℤ)*2^bits)*dX⟩

private theorem affine_coordinates (X X' Y Y' N S m b : ℚ) (hX : X<X') (hN : 0<N) (hS : 0<S) :
    let slope := (Y'/S-Y/S)/(X'/S-X/S)
    let den := N*S*(X'-X)
    (Y/S+slope*(b-X/S) = N*(Y*(X'-X)+(Y'-Y)*(S*b-X))/den) ∧
      slope*m = (N*S)*((Y'-Y)*m)/den := by
  dsimp only
  rw [←sub_div,←sub_div]
  constructor <;> field_simp [sub_ne_zero.mpr hX.ne',hN.ne',hS.ne']

theorem integerWindowSegment_spec (x v : SampleVector) {N bits : ℕ} (hN : 0<N)
    (fx : x.fractionalBits≤bits) (fv : v.fractionalBits≤bits) (i : ℕ) (m b : ℤ)
    (ord : modelDyadicWord x bits i < modelDyadicWord x bits (i+1)) :
    let f := integerWindowSegment x v N bits i m b
    let coeff := segmentCoeffs x v i m b
    0<f.denominator ∧ coeff.1 = (f.intercept:ℚ)/f.denominator ∧
      coeff.2 = (((N*2^bits:ℕ):ℚ)*f.slope)/f.denominator := by
  dsimp only [integerWindowSegment,segmentCoeffs]
  constructor
  · exact mul_pos (mul_pos (by exact_mod_cast hN) (by positivity)) (sub_pos.mpr ord)
  · rw [modelDyadicWord_exact x fx i,modelDyadicWord_exact x fx (i+1),
      modelDyadicWord_exact v fv i,modelDyadicWord_exact v fv (i+1)]
    push_cast
    exact affine_coordinates _ _ _ _ _ _ _ _ (by exact_mod_cast ord) (by exact_mod_cast hN) (by positivity)

end BandCollapse
