import CertificateSignedCells

/-! # Two-sided integration of an archived shift on a common knot partition -/
set_option autoImplicit false
open MeasureTheory
namespace BandCollapse

theorem modelShiftPortion_add (d : SectionSevenData) (k : ℕ) (a b c : ℝ) :
    modelShiftPortion d k a b + modelShiftPortion d k b c = modelShiftPortion d k a c := by
  have cf (x v : SampleVector) : Continuous (packedInterpolant x v) :=
    (nodalWindow_lipschitz (fun i => (x.val i:ℝ)) (fun i => (v.val i:ℝ)) x.lastIndex).choose_spec.continuous
  let g (y : ℝ) := Real.sqrt y * packedInterpolant d.upperNodes d.upperValues y
  have cg : Continuous g := Real.continuous_sqrt.mul (cf _ _)
  have cont : Continuous (fun u : ℝ => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u) *
      (g (u+k)-g (k-u))) := ((cf _ _).comp (continuous_const.mul continuous_id)).mul
    ((cg.comp (continuous_id.add continuous_const)).sub (cg.comp (continuous_const.sub continuous_id)))
  exact intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable a b) (cont.intervalIntegrable b c)

/-- The full integral is exactly the interval from the first to the last lower knot.
Translations and reflections of the upper window do not enlarge that support. -/
theorem modelShift_eq_full_portion {d : SectionSevenData} (hn : 0<d.modulus)
    (valid : d.admissible=true) (k : ℕ) :
    d.modelShift k = modelShiftPortion d k ((d.lowerNodes.val 0:ℝ)/d.modulus)
      ((d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus) := by
  have adm := valid
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have ord := sampleVector_strictMono adm.1.1
  have pos : 0 < (d.modulus:ℝ) := by exact_mod_cast hn
  have ab := ord.monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
    (by simp : d.lowerNodes.lastIndex ∈ Set.Iic d.lowerNodes.lastIndex) (Nat.zero_le _)
  let a := (d.lowerNodes.val 0:ℝ)/d.modulus
  let b := (d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus
  have ale : a ≤ b := div_le_div_of_nonneg_right (Rat.cast_le.mpr ab) pos.le
  unfold SectionSevenData.modelShift Jfun modelShiftPortion
  rw [intervalIntegral.integral_of_le ale, ← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have outside : (d.modulus:ℝ)*u ∉ Set.Icc (d.lowerNodes.val 0:ℝ) (d.lowerNodes.val d.lowerNodes.lastIndex:ℝ) := by
    intro inside
    exact hu ⟨(div_le_iff₀ pos).mpr (mul_comm _ u ▸ inside.1), (le_div_iff₀ pos).mpr (mul_comm _ u ▸ inside.2)⟩
  have zero := nodalWindow_supported (x:=fun i => (d.lowerNodes.val i:ℝ)) (v:=fun i => (d.lowerValues.val i:ℝ))
    (fun _ hi _ hj hij => Rat.cast_lt.mpr (ord hi hj hij)) (by exact_mod_cast adm.2.2.2.2.2.1)
    (by exact_mod_cast adm.2.2.2.2.2.2.1) _ outside
  change packedInterpolant d.lowerNodes d.lowerValues ((d.modulus:ℝ)*u) = 0 at zero
  rw [zero,zero_mul]

/-- The incoming endpoint is supplied by the preceding cell, so there
cannot be unverified gaps or overlaps. Node indices refer to the actual
packed lower window and to the translated and reflected upper windows. -/
structure ModelKnotCell where
  stop : ℚ
  lower : ℕ
  plus : ℕ
  minus : ℕ

/-- Walk a common refinement in increasing u. At a shared knot every
index that meets the knot advances; the reflected mesh moves backwards.
Acceptance still checks both endpoints against the actual three cells. -/
def modelKnotRun (d : SectionSevenData) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → List ModelKnotCell
  | 0, _, _, _ => []
  | n+1, i, j, m =>
    let f := d.lowerNodes.val (i+1)/d.modulus
    let p := d.upperNodes.val (j+1)-k
    let q := (k:ℚ)-d.upperNodes.val m
    let b := min f (min p q)
    ⟨b,i,j,m⟩ :: modelKnotRun d k n (if b=f then i+1 else i)
      (if b=p then j+1 else j) (if b=q then m-1 else m)

private def signedCellBand (d : SectionSevenData) (k scale : ℕ) (a : ℚ) (s : ModelKnotCell) :
    Option (ℚ × ℚ) := do
  let b := s.stop
  if 0<a+k ∧ 0<(k:ℚ)-b ∧ a≤b ∧ onSegment d.lowerNodes s.lower (d.modulus*a) (d.modulus*b) ∧
      onSegment d.upperNodes s.plus (a+k) (b+k) ∧ onSegment d.upperNodes s.minus (k-b) (k-a) then
    let p := commonCellBand d k true s.lower s.plus (a+k) (b+k) scale
    let m := commonCellBand d k false s.lower s.minus (k-b) (k-a) scale
    return (p.1-m.2,p.2-m.1)
  else none

private theorem signedCellBand_sound {d : SectionSevenData} (valid : d.admissible=true)
    {k scale : ℕ} (hs : 0<scale) {a : ℚ} {s : ModelKnotCell} {v : ℚ × ℚ}
    (checked : signedCellBand d k scale a s=some v) :
    modelShiftPortion d k a s.stop ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  unfold signedCellBand at checked
  dsimp only at checked
  split at checked
  next h =>
    obtain ⟨hp,hm,hab,hf,hp',hm'⟩ := h
    have rev : onSegment d.lowerNodes s.lower (d.modulus*s.stop) (d.modulus*a) := by
      simpa [onSegment,min_comm,max_comm] using hf
    obtain rfl := Option.some.inj checked
    exact check_signed_model_cell valid k s.lower s.plus s.lower s.minus a s.stop _ _ scale
      hs hp hm hab hf rev hp' hm' ⟨le_rfl,le_rfl⟩
  next => simp_all

/-- Use an integer accumulator at both endpoints. Each local rounding is
outwards and never increases the denominator for subsequent additions. -/
def modelPartitionBand (d : SectionSevenData) (k scale unit : ℕ) (a b : ℚ) :
    List ModelKnotCell → Option (ℤ × ℤ)
  | [] => if a=b then some (0,0) else none
  | s :: rest => do
    let v ← signedCellBand d k scale a s
    let z ← modelPartitionBand d k scale unit s.stop b rest
    return (⌊v.1*unit⌋+z.1,⌈v.2*unit⌉+z.2)

theorem modelPartitionBand_sound {d : SectionSevenData} (valid : d.admissible=true) {k scale unit : ℕ}
    (hs : 0<scale) (hu : 0<unit) {a b : ℚ} {cells : List ModelKnotCell} {v : ℤ × ℤ}
    (checked : modelPartitionBand d k scale unit a b cells=some v) :
    modelShiftPortion d k a b ∈ Set.Icc ((v.1:ℝ)/unit) ((v.2:ℝ)/unit) := by
  induction cells generalizing a v with
  | nil =>
    simp only [modelPartitionBand] at checked
    split at checked
    next h =>
      subst a
      obtain rfl := Option.some.inj checked
      simp [modelShiftPortion]
    next => contradiction
  | cons s rest ih =>
    cases loc : signedCellBand d k scale a s with
    | none => simp [modelPartitionBand,loc] at checked
    | some e =>
      cases nextVal : modelPartitionBand d k scale unit s.stop b rest with
      | none => simp [modelPartitionBand,loc,nextVal] at checked
      | some z =>
        simp [modelPartitionBand,loc,nextVal] at checked
        obtain rfl := checked
        have realU : 0 < (unit:ℝ) := by exact_mod_cast hu
        have lower : (⌊e.1*unit⌋:ℝ)/unit ≤ (e.1:ℝ) := by
          apply (div_le_iff₀ realU).mpr; exact_mod_cast Int.floor_le (e.1*unit)
        have upper : (e.2:ℝ) ≤ (⌈e.2*unit⌉:ℝ)/unit := by
          apply (le_div_iff₀ realU).mpr; exact_mod_cast Int.le_ceil (e.2*unit)
        have cell := signedCellBand_sound valid hs loc
        have tail := ih nextVal
        rw [← modelShiftPortion_add d k a s.stop b]
        simp only [Int.cast_add,add_div]
        exact ⟨add_le_add (lower.trans cell.1) tail.1,add_le_add (cell.2.trans upper) tail.2⟩

/-- Check the two integer endpoints separately so evaluation uses the
decidable integer equalities, including on a noncomputably packaged window. -/
theorem check_model_partition {d : SectionSevenData} (valid : d.admissible=true)
    {k scale unit : ℕ} (hs : 0<scale) (hu : 0<unit) {a b : ℚ} {cells : List ModelKnotCell}
    (lo hi : ℤ) (test : (modelPartitionBand d k scale unit a b cells).any
      (fun z => z.1 == lo && z.2 == hi) = true) :
    modelShiftPortion d k a b ∈ Set.Icc ((lo:ℝ)/unit) ((hi:ℝ)/unit) := by
  cases h : modelPartitionBand d k scale unit a b cells with
  | none => simp [h] at test
  | some z =>
    obtain ⟨l,r⟩ := z
    simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨rfl,rfl⟩ := test
    exact modelPartitionBand_sound valid hs hu h

/-- A certificate covering the entire lower support bounds the original
signed model shift, with no remaining integrability or support premise. -/
theorem check_full_model_partition {d : SectionSevenData} (hn : 0<d.modulus) (valid : d.admissible=true)
    {k scale unit : ℕ} (hs : 0<scale) (hu : 0<unit) (cells : List ModelKnotCell) {v : ℤ × ℤ}
    (checked : modelPartitionBand d k scale unit (d.lowerNodes.val 0/d.modulus)
      (d.lowerNodes.val d.lowerNodes.lastIndex/d.modulus) cells = some v) :
    d.modelShift k ∈ Set.Icc ((v.1:ℝ)/unit) ((v.2:ℝ)/unit) := by
  rw [modelShift_eq_full_portion hn valid]
  simpa only [Rat.cast_div,Rat.cast_natCast] using modelPartitionBand_sound valid hs hu checked


set_option maxRecDepth 12000
set_option maxHeartbeats 0

/-- The two directed branches on the first 32 common cells, starting at the
first archived lower knot. Both integrations use the physical coordinate u. -/
theorem model_40022_first_shift_prefix_32 :
    modelShiftPortion witness40022 1 (((3602879701896397/1441944514292975927296:ℚ):ℚ):ℝ) (((676012933469/4503599627370496:ℚ):ℚ):ℝ) ∈
      Set.Icc (((68524976028127112:ℤ):ℝ)/((10^24:ℕ):ℝ)) (((68524976028127144:ℤ):ℝ)/((10^24:ℕ):ℝ)) := by
  let cells := modelKnotRun witness40022 1 32 0 2015 2014
  exact check_model_partition witness40022_admissible (k:=1) (scale:=2^128) (unit:=10^24)
    (a:=(3602879701896397/1441944514292975927296:ℚ)) (b:=(676012933469/4503599627370496:ℚ)) (cells:=cells) (by decide) (by decide) 68524976028127112 68524976028127144 (by decide +kernel)

/-- The two directed branches on the first 32 common cells, starting at the
first archived lower knot. Both integrations use the physical coordinate u. -/
theorem model_90014_first_shift_prefix_32 :
    modelShiftPortion witness90014 1 (((3602879701896397/3243096134865022615552:ℚ):ℚ):ℝ) (((13/180028:ℚ):ℚ):ℝ) ∈
      Set.Icc (((112956258627433133:ℤ):ℝ)/((10^24:ℕ):ℝ)) (((112956258627433165:ℤ):ℝ)/((10^24:ℕ):ℝ)) := by
  let cells := modelKnotRun witness90014 1 32 0 2024 2023
  exact check_model_partition witness90014_admissible (k:=1) (scale:=2^128) (unit:=10^24)
    (a:=(3602879701896397/3243096134865022615552:ℚ)) (b:=(13/180028:ℚ)) (cells:=cells) (by decide) (by decide) 112956258627433133 112956258627433165 (by decide +kernel)

/-- The two directed branches on the first 32 common cells, starting at the
first archived lower knot. Both integrations use the physical coordinate u. -/
theorem model_90026_first_shift_prefix_32 :
    modelShiftPortion witness90026 1 (((3602879701896397/3243528480429250183168:ℚ):ℚ):ℝ) (((13/180052:ℚ):ℚ):ℝ) ∈
      Set.Icc (((163089974476058978:ℤ):ℝ)/((10^24:ℕ):ℝ)) (((163089974476059010:ℤ):ℝ)/((10^24:ℕ):ℝ)) := by
  let cells := modelKnotRun witness90026 1 32 0 2024 2023
  exact check_model_partition witness90026_admissible (k:=1) (scale:=2^128) (unit:=10^24)
    (a:=(3602879701896397/3243528480429250183168:ℚ)) (b:=(13/180052:ℚ)) (cells:=cells) (by decide) (by decide) 163089974476058978 163089974476059010 (by decide +kernel)

end BandCollapse
