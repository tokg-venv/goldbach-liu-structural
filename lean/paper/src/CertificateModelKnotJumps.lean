import CertificateCommonMesh

/-! # An endpoint jump formula for the two signed model branches -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- Value left after subtracting the affine-product boundary term from
the primitive, with reversed sign. Its jump needs one square root. -/
def modelKnotCorrection (c d e f x : ℝ) : ℝ :=
  Real.sqrt x * ((4/15)*x^2*(d*e+c*f)+(8/21)*x^3*d*f)

theorem sqrtAffinePrimitive_boundary (c d e f x : ℝ) :
    sqrtAffinePrimitive c d e f x =
      (2/3)*x*Real.sqrt x*((c+d*x)*(e+f*x))-modelKnotCorrection c d e f x := by
  unfold sqrtAffinePrimitive modelKnotCorrection
  ring

/-- At an interior knot the value terms agree by continuity of the polygonal
windows. The surviving contribution is the jump of the correction. Coefficients
with index n describe the continuation to the right of the last knot. -/
theorem sqrtAffinePrimitive_sum_jumps (n : ℕ) (x c d e f : ℕ → ℝ)
    (glue : ∀ i<n, (c i+d i*x (i+1))*(e i+f i*x (i+1)) =
      (c (i+1)+d (i+1)*x (i+1))*(e (i+1)+f (i+1)*x (i+1))) :
    let F := fun i => sqrtAffinePrimitive (c i) (d i) (e i) (f i)
    let J := fun i => modelKnotCorrection (c i) (d i) (e i) (f i)
    ∑ i ∈ Finset.range n, (F i (x (i+1))-F i (x i)) =
      F n (x n)-F 0 (x 0)+
        ∑ i ∈ Finset.range n, (J (i+1) (x (i+1))-J i (x (i+1))) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih (fun i hi => glue i (by omega))]
    have h := glue n (by omega)
    rw [sqrtAffinePrimitive_boundary (c n) (d n) (e n) (f n) (x (n+1)),h,
      sqrtAffinePrimitive_boundary (c (n+1)) (d (n+1)) (e (n+1)) (f (n+1)) (x (n+1))]
    ring

/-- With zero exterior product the value terms at the support endpoints
vanish. One signed coefficient per knot, multiplied by its square root,
determines the complete integral. -/
theorem modelBranch_jumps_of_cells {F : ℝ → ℝ} (n : ℕ) (x c d e f : ℕ → ℝ)
    (cells : ∀ i<n, (∫ y in x i..x (i+1), F y) =
      sqrtAffinePrimitive (c i) (d i) (e i) (f i) (x (i+1))-
      sqrtAffinePrimitive (c i) (d i) (e i) (f i) (x i))
    (integrable : ∀ i<n, IntervalIntegrable F volume (x i) (x (i+1)))
    (glue : ∀ i<n, (c i+d i*x (i+1))*(e i+f i*x (i+1)) =
      (c (i+1)+d (i+1)*x (i+1))*(e (i+1)+f (i+1)*x (i+1)))
    (start : (c 0+d 0*x 0)*(e 0+f 0*x 0)=0)
    (finish : (c n+d n*x n)*(e n+f n*x n)=0) :
    let J := fun i => modelKnotCorrection (c i) (d i) (e i) (f i)
    (∫ y in x 0..x n, F y) = J 0 (x 0)-J n (x n)+
      ∑ i ∈ Finset.range n, (J (i+1) (x (i+1))-J i (x (i+1))) := by
  dsimp only
  rw [←intervalIntegral.sum_integral_adjacent_intervals integrable]
  rw [Finset.sum_congr rfl (fun i h => cells i (Finset.mem_range.mp h)),
    sqrtAffinePrimitive_sum_jumps n x c d e f glue]
  dsimp only
  rw [sqrtAffinePrimitive_boundary (c n) (d n) (e n) (f n) (x n),
    sqrtAffinePrimitive_boundary (c 0) (d 0) (e 0) (f 0) (x 0),start,finish]
  ring


/-- Rational coefficients selected by one pair of indices in the packed data. -/
def archivedModelCoeffs (d : SectionSevenData) (k : ℕ) (positive : Bool) (i j : ℕ) :
    (ℚ × ℚ) × (ℚ × ℚ) :=
  (segmentCoeffs d.lowerNodes d.lowerValues i (shiftSlope d positive) (-(shiftSlope d positive*k)),
   segmentCoeffs d.upperNodes d.upperValues j 1 0)

def modelPieceValue (v : (ℚ × ℚ) × (ℚ × ℚ)) (x : ℚ) : ℚ :=
  (v.1.1+v.1.2*x)*(v.2.1+v.2.2*x)

/-- Compute the rational multiplier first. An unchanged multiplier gives
exactly zero at the knot, independently of the square root. -/
def modelJumpFactor (v : (ℚ × ℚ) × (ℚ × ℚ)) (x : ℚ) : ℚ :=
  (4/15)*x^2*(v.1.2*v.2.1+v.1.1*v.2.2)+(8/21)*x^3*v.1.2*v.2.2

private theorem modelCorrection_factor (v : (ℚ × ℚ) × (ℚ × ℚ)) (x : ℚ) :
    modelKnotCorrection v.1.1 v.1.2 v.2.1 v.2.2 x = Real.sqrt (x:ℝ)*(modelJumpFactor v x:ℝ) := by
  dsimp [modelKnotCorrection,modelJumpFactor]
  push_cast
  ring

private theorem segmentCoeffs_at_knot (x w : SampleVector) {i : ℕ} (hi : i<x.lastIndex)
    (ord : StrictMonoOn x.val (Set.Iic x.lastIndex)) {m c y : ℚ}
    (inside : x.val i ≤ m*y+c ∧ m*y+c ≤ x.val (i+1)) :
    packedInterpolant x w ((m*y+c:ℚ):ℝ) =
      ((segmentCoeffs x w i m c).1:ℝ)+((segmentCoeffs x w i m c).2:ℝ)*(y:ℝ) := by
  have within : ((m*y+c:ℚ):ℝ) ∈ Set.Icc (x.val i:ℝ) (x.val (i+1):ℝ) :=
    ⟨Rat.cast_le.mpr inside.1,Rat.cast_le.mpr inside.2⟩
  rw [packedInterpolant,nodalWindow_on_cell (fun _ l _ r h => Rat.cast_lt.mpr (ord l r h)) hi within]
  simp only [segmentCoeffs,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div]
  ring

private theorem archived_model_seam {d : SectionSevenData} (valid : d.admissible=true) (k : ℕ)
    (positive : Bool) {i j i' j' : ℕ} {a b c : ℚ}
    (h1 : onSegment d.lowerNodes i (shiftSlope d positive*a-shiftSlope d positive*k)
      (shiftSlope d positive*b-shiftSlope d positive*k)) (h2 : onSegment d.upperNodes j a b)
    (h3 : onSegment d.lowerNodes i' (shiftSlope d positive*b-shiftSlope d positive*k)
      (shiftSlope d positive*c-shiftSlope d positive*k)) (h4 : onSegment d.upperNodes j' b c) :
    modelPieceValue (archivedModelCoeffs d k positive i j) b =
      modelPieceValue (archivedModelCoeffs d k positive i' j') b := by
  have adm := valid
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have atR {x : SampleVector} {r : ℕ} {u v : ℚ} (t : onSegment x r u v) :
      x.val r≤v ∧ v≤x.val (r+1) :=
    ⟨t.2.1.trans (min_le_right ..),(le_max_right ..).trans t.2.2⟩
  have atL {x : SampleVector} {r : ℕ} {u v : ℚ} (t : onSegment x r u v) :
      x.val r≤u ∧ u≤x.val (r+1) :=
    ⟨t.2.1.trans (min_le_left ..),(le_max_left ..).trans t.2.2⟩
  let m := shiftSlope d positive
  have low (r : ℕ) (hr : r<d.lowerNodes.lastIndex)
      (h : d.lowerNodes.val r ≤ m*b-m*k ∧ m*b-m*k≤d.lowerNodes.val (r+1)) :=
    segmentCoeffs_at_knot d.lowerNodes d.lowerValues hr (sampleVector_strictMono adm.1.1)
      (m:=m) (c:=-(m*k)) (y:=b) (by simpa only [sub_eq_add_neg] using h)
  have high (r : ℕ) (hr : r<d.upperNodes.lastIndex)
      (h : d.upperNodes.val r≤b ∧ b≤d.upperNodes.val (r+1)) :=
    segmentCoeffs_at_knot d.upperNodes d.upperValues hr (sampleVector_strictMono adm.1.2)
      (m:=1) (c:=0) (y:=b) (by simpa using h)
  exact_mod_cast congrArg₂ (fun s t : ℝ => s*t)
    ((low i h1.1 (atR h1)).symm.trans (low i' h3.1 (atL h3)))
    ((high j h2.1 (atR h2)).symm.trans (high j' h4.1 (atL h4)))

/-- The integral of the original archived branch on n+1 cells. All conditions
are rational checks of the data and the proposed mesh. The interpolation itself
proves continuity at the internal seams. No exterior cell is required. -/
theorem archived_model_branch_jumps (d : SectionSevenData) (valid : d.admissible=true)
    (k n : ℕ) (positive : Bool) (x : ℕ → ℚ) (i j : ℕ → ℕ)
    (order : ∀ t≤n, 0<x t ∧ x t≤x (t+1))
    (lower : ∀ t≤n, onSegment d.lowerNodes (i t) (shiftSlope d positive*x t-shiftSlope d positive*k)
      (shiftSlope d positive*x (t+1)-shiftSlope d positive*k))
    (upper : ∀ t≤n, onSegment d.upperNodes (j t) (x t) (x (t+1))) :
    let v := fun t => archivedModelCoeffs d k positive (i t) (j t)
    let F := fun t z => sqrtAffinePrimitive (v t).1.1 (v t).1.2 (v t).2.1 (v t).2.2 (x z)
    let J := fun t z => modelJumpFactor (v t) (x z)
    (∫ y in (x 0:ℝ)..(x (n+1):ℝ), modelBranch d k positive y) =
      F n (n+1)-F 0 0+
      ∑ t ∈ Finset.range n, Real.sqrt (x (t+1):ℝ)*((J (t+1) (t+1)-J t (t+1):ℚ):ℝ) := by
  let v := fun t => archivedModelCoeffs d k positive (i t) (j t)
  let F := fun t z => sqrtAffinePrimitive (v t).1.1 (v t).1.2 (v t).2.1 (v t).2.2 (x z)
  have cf (u w : SampleVector) : Continuous (packedInterpolant u w) :=
    (nodalWindow_lipschitz (fun t => (u.val t:ℝ)) (fun t => (w.val t:ℝ)) u.lastIndex).choose_spec.continuous
  have cb : Continuous (modelBranch d k positive) :=
    (Real.continuous_sqrt.mul ((cf _ _).comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul (cf _ _)
  have cells (t : ℕ) (ht : t≤n) :
      (∫ y in (x t:ℝ)..(x (t+1):ℝ), modelBranch d k positive y) = F t (t+1)-F t t := by
    rw [intervalIntegral.integral_of_le (Rat.cast_le.mpr (order t ht).2),←integral_Icc_eq_integral_Ioc]
    exact modelBranch_cell_integral valid k positive (i t) (j t) (order t ht).1 (order t ht).2 (lower t ht) (upper t ht)
  have glue (t : ℕ) (ht : t<n) : modelPieceValue (v t) (x (t+1)) = modelPieceValue (v (t+1)) (x (t+1)) :=
    archived_model_seam valid k positive (lower t ht.le) (upper t ht.le) (lower _ ht) (upper _ ht)
  have E := sqrtAffinePrimitive_sum_jumps n (fun t => (x t:ℝ)) (fun t => ((v t).1.1:ℝ))
    (fun t => ((v t).1.2:ℝ)) (fun t => ((v t).2.1:ℝ)) (fun t => ((v t).2.2:ℝ))
    (fun t ht => by exact_mod_cast glue t ht)
  dsimp only at E ⊢
  simp_rw [modelCorrection_factor] at E
  rw [←intervalIntegral.sum_integral_adjacent_intervals (f:=modelBranch d k positive)
    (fun (t : ℕ) (_ : t<n+1) => cb.intervalIntegrable (μ:=volume) (x t:ℝ) (x (t+1):ℝ))]
  rw [Finset.sum_range_succ,cells _ le_rfl,Finset.sum_congr rfl (fun t ht => cells t (Finset.mem_range.mp ht).le)]
  change (∑ t ∈ Finset.range n, (F t (t+1)-F t t)) + (F n (n+1)-F n n) = _
  change (∑ t ∈ Finset.range n, (F t (t+1)-F t t)) = F n n-F 0 0+_ at E
  rw [E]
  simp only [Rat.cast_sub,mul_sub]
  dsimp only [F,v]
  ring

end BandCollapse
