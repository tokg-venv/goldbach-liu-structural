import CertificateCellMoments
import CertificateModelShifts

/-! # Exact model integration on common cells of the two archived meshes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The lower window is tabulated in m=Nu. In the integration variable
y=k+u or y=k-u its coordinate is respectively N(y-k) or -N(y-k). -/
def shiftSlope (d : SectionSevenData) (positive : Bool) : ℚ :=
  if positive then d.modulus else -(d.modulus : ℚ)

def modelBranch (d : SectionSevenData) (k : ℕ) (positive : Bool) (y : ℝ) : ℝ :=
  Real.sqrt y * packedInterpolant d.lowerNodes d.lowerValues ((shiftSlope d positive : ℝ)*(y-k)) *
    packedInterpolant d.upperNodes d.upperValues y

/-- The two branches of the archived model integral, both oriented in
increasing y. Reflection preserves Lebesgue measure. -/
theorem modelShift_eq_branch_difference {d : SectionSevenData} (hn : 0<d.modulus)
    (valid : d.admissible = true) (k : ℕ) :
    d.modelShift k = (∫ y, modelBranch d k true y) - ∫ y, modelBranch d k false y := by
  let f := fun u : ℝ => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u)
  let g := fun y : ℝ => Real.sqrt y * packedInterpolant d.upperNodes d.upperValues y
  have cf (x v : SampleVector) : Continuous (packedInterpolant x v) :=
    (nodalWindow_lipschitz (fun i => (x.val i:ℝ)) (fun i => (v.val i:ℝ)) x.lastIndex).choose_spec.continuous
  have fc : Continuous f := (cf _ _).comp (continuous_const.mul continuous_id)
  have gc : Continuous g := Real.continuous_sqrt.mul (cf _ _)
  have adm := valid
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have hp : 0<(d.modulus:ℝ) := by exact_mod_cast hn
  have ord := sampleVector_strictMono adm.1.1
  have fs : HasCompactSupport f := by
    apply HasCompactSupport.intro (K:=Set.Icc ((d.lowerNodes.val 0:ℝ)/d.modulus)
      ((d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus)) isCompact_Icc
    intro u hu
    apply nodalWindow_supported (x:=fun i => (d.lowerNodes.val i:ℝ)) (v:=fun i => (d.lowerValues.val i:ℝ))
      (fun _ hi _ hj hij => Rat.cast_lt.mpr (ord hi hj hij))
      (by exact_mod_cast adm.2.2.2.2.2.1) (by exact_mod_cast adm.2.2.2.2.2.2.1)
    intro h
    exact hu ⟨(div_le_iff₀ hp).mpr (mul_comm _ u ▸ h.1), (le_div_iff₀ hp).mpr (mul_comm _ u ▸ h.2)⟩
  have ip : Integrable (fun u : ℝ => f u*g (u+k)) :=
    (fc.mul (gc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport fs.mul_right
  have im : Integrable (fun u : ℝ => f u*g (k-u)) :=
    (fc.mul (gc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport fs.mul_right
  have plus (u : ℝ) : f u*g (u+k)=modelBranch d k true (u+k) := by simp [modelBranch,shiftSlope,f,g]; ring
  have minus (u : ℝ) : f u*g (k-u)=modelBranch d k false (k-u) := by simp [modelBranch,shiftSlope,f,g]; ring
  change (∫ u, f u*(g (u+k)-g (k-u))) = _
  simp_rw [mul_sub]
  rw [integral_sub ip im]
  simp_rw [plus,minus]
  rw [integral_add_right_eq_self]
  congr 1
  simpa using MeasureTheory.integral_sub_left_eq_self (modelBranch d k false) volume (k:ℝ)

/-- The signed model contribution on an interval in the original variable
u. Common knots are increasing in y on both branches; reflection exchanges
the endpoints of the second interval. -/
def modelShiftPortion (d : SectionSevenData) (k : ℕ) (a b : ℝ) : ℝ :=
  ∫ u in a..b, packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u) *
    (Real.sqrt (u+k)*packedInterpolant d.upperNodes d.upperValues (u+k) -
      Real.sqrt (k-u)*packedInterpolant d.upperNodes d.upperValues (k-u))

theorem modelShiftPortion_eq_branches (d : SectionSevenData) (k : ℕ) {a b : ℝ} (hab : a≤b) :
    modelShiftPortion d k a b =
      (∫ y in Set.Icc (a+k) (b+k), modelBranch d k true y) -
        ∫ y in Set.Icc (k-b) (k-a), modelBranch d k false y := by
  have cf (x v : SampleVector) : Continuous (packedInterpolant x v) :=
    (nodalWindow_lipschitz (fun i => (x.val i:ℝ)) (fun i => (v.val i:ℝ)) x.lastIndex).choose_spec.continuous
  have cb (sgn : Bool) : Continuous (modelBranch d k sgn) :=
    (Real.continuous_sqrt.mul ((cf _ _).comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul (cf _ _)
  have plus : IntervalIntegrable (fun u : ℝ => modelBranch d k true (u+k)) volume a b := ((cb true).comp (continuous_id.add (continuous_const (y:=(k:ℝ))))).intervalIntegrable (μ:=volume) a b
  have minus : IntervalIntegrable (fun u : ℝ => modelBranch d k false (k-u)) volume a b := ((cb false).comp ((continuous_const (y:=(k:ℝ))).sub continuous_id)).intervalIntegrable (μ:=volume) a b
  have eq (u : ℝ) : packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u) *
      (Real.sqrt (u+k)*packedInterpolant d.upperNodes d.upperValues (u+k) -
        Real.sqrt (k-u)*packedInterpolant d.upperNodes d.upperValues (k-u)) =
      modelBranch d k true (u+k) - modelBranch d k false (k-u) := by
    simp [modelBranch,shiftSlope]
    ring
  rw [modelShiftPortion]
  simp_rw [eq]
  rw [intervalIntegral.integral_sub plus minus,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_of_le (add_le_add_left hab _),
    intervalIntegral.integral_of_le (sub_le_sub_left hab _)]
  simp only [integral_Icc_eq_integral_Ioc]

/-- Intercept and slope in the physical coordinate y of a packed mesh
segment evaluated at m*y+b. All coefficients are rational. -/
def segmentCoeffs (x v : SampleVector) (i : ℕ) (m b : ℚ) : ℚ × ℚ :=
  let s := (v.val (i+1)-v.val i)/(x.val (i+1)-x.val i)
  (v.val i+s*(b-x.val i),s*m)

private theorem segmentCoeffs_sound {x v : SampleVector} {i : ℕ}
    (order : StrictMonoOn x.val (Set.Iic x.lastIndex)) (hi : i<x.lastIndex)
    {m b : ℚ} {y : ℝ} (inside : (m:ℝ)*y+b ∈ Set.Icc (x.val i:ℝ) (x.val (i+1):ℝ)) :
    packedInterpolant x v ((m:ℝ)*y+b) = ((segmentCoeffs x v i m b).1:ℝ)+((segmentCoeffs x v i m b).2:ℝ)*y := by
  rw [packedInterpolant,nodalWindow_on_cell (fun _ hl _ hr h => Rat.cast_lt.mpr (order hl hr h)) hi inside]
  simp only [segmentCoeffs,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div]
  ring

/-- Rational knot checks for both endpoints of a common cell. The lower
mesh may be traversed in reverse. -/
def onSegment (x : SampleVector) (i : ℕ) (u v : ℚ) : Prop :=
  i<x.lastIndex ∧ x.val i ≤ min u v ∧ max u v ≤ x.val (i+1)

instance (x : SampleVector) (i : ℕ) (u v : ℚ) : Decidable (onSegment x i u v) := by unfold onSegment; infer_instance

private theorem inside_segment {x : SampleVector} {i : ℕ} {a b m c : ℚ}
    (h : onSegment x i (m*a+c) (m*b+c)) {y : ℝ} (hy : y ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    (m:ℝ)*y+c ∈ Set.Icc (x.val i:ℝ) (x.val (i+1):ℝ) := by
  have i0 := Rat.cast_le (K:=ℝ) |>.mpr (h.2.1.trans (min_le_left ..))
  have i1 := Rat.cast_le (K:=ℝ) |>.mpr (h.2.1.trans (min_le_right ..))
  have j0 := Rat.cast_le (K:=ℝ) |>.mpr ((le_max_left ..).trans h.2.2)
  have j1 := Rat.cast_le (K:=ℝ) |>.mpr ((le_max_right ..).trans h.2.2)
  push_cast at i0 i1 j0 j1
  rcases le_total 0 (m:ℝ) with hm|hm
  · exact ⟨i0.trans (add_le_add_left (mul_le_mul_of_nonneg_left hy.1 hm) _),
      (add_le_add_left (mul_le_mul_of_nonneg_left hy.2 hm) _).trans j1⟩
  · exact ⟨i1.trans (add_le_add_left (mul_le_mul_of_nonpos_left hy.2 hm) _),
      (add_le_add_left (mul_le_mul_of_nonpos_left hy.1 hm) _).trans j0⟩

/-- Exact integral of the original branch on one common cell. The only
irrational operations remaining are square roots at the two endpoints. -/
theorem modelBranch_cell_integral {d : SectionSevenData} (valid : d.admissible=true) (k : ℕ)
    (positive : Bool) (i j : ℕ) {a b : ℚ} (ha : 0<a) (hab : a≤b)
    (hf : onSegment d.lowerNodes i (shiftSlope d positive*a-shiftSlope d positive*k)
      (shiftSlope d positive*b-shiftSlope d positive*k)) (hg : onSegment d.upperNodes j a b) :
    let f := segmentCoeffs d.lowerNodes d.lowerValues i (shiftSlope d positive) (-(shiftSlope d positive*k))
    let g := segmentCoeffs d.upperNodes d.upperValues j 1 0
    (∫ y in Set.Icc (a:ℝ) (b:ℝ), modelBranch d k positive y) =
      sqrtAffinePrimitive f.1 f.2 g.1 g.2 b - sqrtAffinePrimitive f.1 f.2 g.1 g.2 a := by
  dsimp only
  rw [← integral_sqrt_affine_product (by exact_mod_cast ha : 0<(a:ℝ)) (Rat.cast_le.mpr hab)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have adm := valid
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  let m := shiftSlope d positive
  have lf : onSegment d.lowerNodes i (m*a+ -(m*k)) (m*b+ -(m*k)) := by simpa only [m,sub_eq_add_neg] using hf
  have rt : onSegment d.upperNodes j (1*a+0) (1*b+0) := by simpa only [one_mul,add_zero] using hg
  have L := segmentCoeffs_sound (v:=d.lowerValues) (sampleVector_strictMono adm.1.1) hf.1 (inside_segment lf hy)
  have U := segmentCoeffs_sound (v:=d.upperValues) (sampleVector_strictMono adm.1.2) hg.1 (inside_segment rt hy)
  simp only [Rat.cast_one,one_mul,Rat.cast_zero,add_zero] at U
  simp only [Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast] at L
  unfold modelBranch
  rw [show ((shiftSlope d positive : ℚ):ℝ)*(y-k)=(m:ℝ)*y+ -((m:ℝ)*k) by dsimp [m]; ring,L,U]

end BandCollapse
