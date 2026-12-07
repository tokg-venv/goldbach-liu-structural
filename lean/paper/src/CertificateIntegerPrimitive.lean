import CertificateCommonMeshBounds

/-! # An integer evaluation of the exact signed model antiderivative -/

set_option autoImplicit false
namespace BandCollapse
open MeasureTheory

/-- At the coordinate x the affine function takes the value
(intercept+slope·B·x)/denominator. B is shared by the entire mesh. -/
structure IntegerModelAffine where
  intercept : ℤ
  slope : ℤ
  denominator : ℤ

/-- Numerator of the polynomial multiplying sqrt(X/B). It handles arbitrary signs
and needs only integer arithmetic at the archived knots. -/
def modelPrimitiveNumerator (f g : IntegerModelAffine) (X : ℕ) : ℤ :=
  let x := (X : ℤ)
  2*x*(35*f.intercept*g.intercept +
    x*(21*(f.intercept*g.slope+f.slope*g.intercept)+15*x*f.slope*g.slope))

def modelPrimitiveDenominator (f g : IntegerModelAffine) (B : ℕ) : ℤ :=
  105*(B:ℤ)*f.denominator*g.denominator

def modelRootNumerators (f g : IntegerModelAffine) (B R X : ℕ) : ℤ × ℤ :=
  let p := modelPrimitiveNumerator f g X
  let r := (Nat.sqrt (X*R^2/B):ℤ)
  (r*p+min 0 p,r*p+max 0 p)

/-- Produce outward-rounded fixed-point bounds on one full antiderivative
difference. Only two integer divisions are needed for the final endpoints. -/
def integerModelCell (f g : IntegerModelAffine) (B R unit a b : ℕ) : ℤ × ℤ :=
  let l := modelRootNumerators f g B R a
  let h := modelRootNumerators f g B R b
  let den := (R:ℤ)*modelPrimitiveDenominator f g B
  (((unit:ℤ)*(h.1-l.2))/den,-((-(unit:ℤ)*(h.2-l.1))/den))

private theorem model_primitive_polynomial (f g : IntegerModelAffine) {B : ℕ} (hB : 0<B)
    (hf : 0<f.denominator) (hg : 0<g.denominator) (X : ℕ) :
    sqrtAffinePrimitive (f.intercept/f.denominator) ((B:ℝ)*f.slope/f.denominator)
      (g.intercept/g.denominator) ((B:ℝ)*g.slope/g.denominator) (X/B) =
      Real.sqrt ((X:ℝ)/B) * (modelPrimitiveNumerator f g X:ℝ)/(modelPrimitiveDenominator f g B:ℝ) := by
  dsimp only [sqrtAffinePrimitive,modelPrimitiveDenominator,modelPrimitiveNumerator]
  push_cast
  field_simp [show (B:ℝ)≠0 by exact_mod_cast hB.ne',
    show (f.denominator:ℝ)≠0 by exact_mod_cast hf.ne',show (g.denominator:ℝ)≠0 by exact_mod_cast hg.ne']
  ring

private theorem root_interval_numerators (f g : IntegerModelAffine) {B R : ℕ}
    (hB : 0<B) (hR : 0<R) (X : ℕ) :
    (R:ℝ)*Real.sqrt ((X:ℝ)/B)*(modelPrimitiveNumerator f g X:ℝ) ∈
      Set.Icc ((modelRootNumerators f g B R X).1:ℝ) ((modelRootNumerators f g B R X).2:ℝ) := by
  let r := Nat.sqrt (X*R^2/B)
  let p := modelPrimitiveNumerator f g X
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  obtain ⟨l,h⟩ := scaled_sqrt_ratio X B R hB hR
  have low : (r:ℝ) ≤ (R:ℝ)*Real.sqrt ((X:ℝ)/B) := by
    simpa only [mul_comm (R:ℝ)] using (div_le_iff₀ hr).mp l
  have high : (R:ℝ)*Real.sqrt ((X:ℝ)/B) ≤ (r:ℝ)+1 := by
    simpa only [mul_comm (R:ℝ),Nat.cast_add_one] using (le_div_iff₀ hr).mp h
  change _ ∈ Set.Icc (((r:ℤ)*p+min 0 p:ℤ):ℝ) (((r:ℤ)*p+max 0 p:ℤ):ℝ)
  by_cases hp : 0≤p
  · rw [min_eq_left hp,max_eq_right hp]
    push_cast
    have hpr : (0:ℝ)≤p := by exact_mod_cast hp
    exact ⟨by simpa only [add_zero] using mul_le_mul_of_nonneg_right low hpr,
      by simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right high hpr⟩
  · have hp' : p≤0 := le_of_not_ge hp
    rw [min_eq_right hp',max_eq_left hp']
    push_cast
    have hpr : (p:ℝ)≤0 := by exact_mod_cast hp'
    exact ⟨by simpa only [add_mul,one_mul] using mul_le_mul_of_nonpos_right high hpr,
      by simpa only [add_zero] using mul_le_mul_of_nonpos_right low hpr⟩

private theorem model_floor_sound (n d : ℤ) (hd : 0<d) : ((n/d:ℤ):ℝ) ≤ (n:ℝ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2
  exact_mod_cast Int.ediv_mul_le n hd.ne'

/-- The integer checker encloses the exact real primitive difference. Its denominator
and square-root resolution are explicit so the two branches can be certified independently. -/
theorem integerModelCell_sound (f g : IntegerModelAffine) {B R unit : ℕ}
    (hB : 0<B) (hR : 0<R) (hU : 0<unit) (hf : 0<f.denominator) (hg : 0<g.denominator) (a b : ℕ) :
    let F := sqrtAffinePrimitive (f.intercept/f.denominator) ((B:ℝ)*f.slope/f.denominator)
      (g.intercept/g.denominator) ((B:ℝ)*g.slope/g.denominator)
    F ((b:ℝ)/B)-F ((a:ℝ)/B) ∈ Set.Icc
      (((integerModelCell f g B R unit a b).1:ℝ)/unit) (((integerModelCell f g B R unit a b).2:ℝ)/unit) := by
  let den := modelPrimitiveDenominator f g B
  let D := (R:ℤ)*den
  have hd : 0<den := by dsimp [den,modelPrimitiveDenominator]; positivity
  have hD : 0<D := mul_pos (by exact_mod_cast hR) hd
  have hU' : (0:ℝ)<unit := by exact_mod_cast hU
  have dr : (0:ℝ)<D := by exact_mod_cast hD
  let lo := (modelRootNumerators f g B R b).1-(modelRootNumerators f g B R a).2
  let hi := (modelRootNumerators f g B R b).2-(modelRootNumerators f g B R a).1
  let F := sqrtAffinePrimitive (f.intercept/f.denominator) ((B:ℝ)*f.slope/f.denominator)
    (g.intercept/g.denominator) ((B:ℝ)*g.slope/g.denominator)
  have scaled (x : ℕ) : (D:ℝ)*F ((x:ℝ)/B) =
      (R:ℝ)*Real.sqrt ((x:ℝ)/B)*(modelPrimitiveNumerator f g x:ℝ) := by
    rw [show F ((x:ℝ)/B)=_ from model_primitive_polynomial f g hB hf hg x]
    change (((R:ℤ)*den:ℤ):ℝ)*(_/ (den:ℝ)) = _
    push_cast
    field_simp [show (den:ℝ)≠0 by exact_mod_cast hd.ne']
  have A := root_interval_numerators f g hB hR a
  have Z := root_interval_numerators f g hB hR b
  rw [←scaled] at A Z
  have rawL : (lo:ℝ)/D ≤ F (b/B)-F (a/B) := by
    apply (div_le_iff₀ dr).2
    dsimp only [lo]
    push_cast
    nlinarith only [sub_le_sub Z.1 A.2]
  have rawH : F (b/B)-F (a/B) ≤ (hi:ℝ)/D := by
    apply (le_div_iff₀ dr).2
    dsimp only [hi]
    push_cast
    nlinarith only [sub_le_sub Z.2 A.1]
  change _ ∈ Set.Icc (((((unit:ℤ)*lo)/D:ℤ):ℝ)/unit) (((-((-(unit:ℤ)*hi)/D):ℤ):ℝ)/unit)
  have left := model_floor_sound ((unit:ℤ)*lo) D hD
  have right := model_floor_sound (-(unit:ℤ)*hi) D hD
  push_cast at left right ⊢
  constructor
  · apply le_trans _ rawL
    apply (div_le_iff₀ hU').2
    exact left.trans_eq (by ring)
  · apply rawH.trans
    apply (le_div_iff₀ hU').2
    linarith only [show -((unit:ℝ)*hi/D) = -(unit:ℝ)*hi/D by ring,right,
      show (hi:ℝ)/D*unit = (unit:ℝ)*hi/D by ring]

end BandCollapse
