import CertificateIntegerPrimitive

/-! # Exact binary scaling for the archived primitive checker -/
set_option autoImplicit false
namespace BandCollapse

/-- At 96 fractional bits, division by the modulus alone suffices for the
160-bit square root used at each endpoint. -/
theorem primitive_root_binary (X n : ℕ) :
    (X*(2^160)^2/(n*2^96)).sqrt = ((X <<< 224)/n).sqrt := by
  rw [Nat.shiftLeft_eq,show X*(2^160)^2=(X*2^224)*2^96 by ring]
  rw [Nat.mul_div_mul_right _ _ (by positivity)]

set_option exponentiation.threshold 512 in
/-- After cancelling the common factor 2^27, the arithmetic right shift
implements the same floor even for negative endpoint numerators. -/
theorem primitive_floor_binary (p d : ℤ) :
    ((10:ℤ)^27*p)/((2:ℤ)^160*(2^96)^3*d) = ((p*(5:ℤ)^27) >>> (421:ℕ))/d := by
  rw [Int.shiftRight_eq_div_pow,Int.ediv_ediv_of_nonneg (by positivity)]
  rw [show (10:ℤ)^27*p = 2^27*(p*(5:ℤ)^27) by ring,
      show (2:ℤ)^160*(2^96)^3*d = 2^27*((↑((2:ℕ)^421):ℤ)*d) by push_cast; ring]
  exact Int.mul_ediv_mul_of_pos _ _ (by positivity)

/-- Signed endpoints for the polynomial times the scaled knot square root. -/
def modelBinaryRootNumerators (f g : IntegerModelAffine) (n X : ℕ) : ℤ × ℤ :=
  let p := modelPrimitiveNumerator f g X
  let r : ℤ := ((X <<< 224)/n).sqrt
  (r*p+min 0 p,r*p+max 0 p)

/-- Both directed endpoints coincide with the certified cell evaluator.
The two affine denominators are their mesh widths in 96-bit fixed point. -/
theorem integerModelCell_binary (f g : IntegerModelAffine) (n a b : ℕ) (fw gw : ℤ)
    (hf : f.denominator=2^96*fw) (hg : g.denominator=2^96*gw) :
    let l := modelBinaryRootNumerators f g n a
    let r := modelBinaryRootNumerators f g n b
    let d : ℤ := 105*n*fw*gw
    integerModelCell f g (n*2^96) (2^160) (10^27) a b =
      ((((r.1-l.2)*5^27) >>> (421:ℕ))/d,-((((-(r.2-l.1))*5^27) >>> (421:ℕ))/d)) := by
  have roots (X : ℕ) : modelRootNumerators f g (n*2^96) (2^160) X = modelBinaryRootNumerators f g n X := by
    unfold modelRootNumerators modelBinaryRootNumerators
    rw [primitive_root_binary]
  dsimp only
  unfold integerModelCell
  simp only [roots,modelPrimitiveDenominator,hf,hg,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2:ℤ)^160*(105*(n*2^96)*(2^96*fw)*(2^96*gw)) =
    2^160*(2^96)^3*(105*n*fw*gw) by ring]
  rw [neg_mul,← mul_neg (10^27 : ℤ),primitive_floor_binary,primitive_floor_binary]

end BandCollapse
