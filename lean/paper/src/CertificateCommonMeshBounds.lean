import CertificateCommonMesh

/-! # Rational endpoint enclosures of the exact model primitive -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private def rootBand (scale : ℕ) (x : ℚ) : ℚ × ℚ :=
  let z := Nat.sqrt (x.num.toNat*scale^2/x.den)
  ((z:ℚ)/scale,((z:ℚ)+1)/scale)

private theorem rootBand_sound (scale : ℕ) {x : ℚ} (hs : 0<scale) (hx : 0≤x) :
    Real.sqrt (x:ℝ) ∈ Set.Icc ((rootBand scale x).1:ℝ) ((rootBand scale x).2:ℝ) := by
  have h := scaled_sqrt_ratio x.num.toNat x.den scale x.den_pos hs
  have he : (x.num.toNat:ℝ)/(x.den:ℝ)=(x:ℝ) := by
    have e : (x.num.toNat:ℝ) = (x.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
    rw [e]; exact (Rat.cast_def _).symm
  rw [he] at h
  simpa only [rootBand,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one] using h

private def primitiveBand (scale : ℕ) (f g : ℚ × ℚ) (x : ℚ) : ℚ × ℚ :=
  let p := (2/3)*(f.1*g.1)*x+(2/5)*(f.1*g.2+f.2*g.1)*x^2+(2/7)*(f.2*g.2)*x^3
  bandProduct (rootBand scale x) (p,p)

private theorem primitiveBand_sound {scale : ℕ} (hs : 0<scale) (f g : ℚ × ℚ) {x : ℚ} (hx : 0≤x) :
    sqrtAffinePrimitive f.1 f.2 g.1 g.2 x ∈
      Set.Icc ((primitiveBand scale f g x).1:ℝ) ((primitiveBand scale f g x).2:ℝ) := by
  let p := (2/3)*(f.1*g.1)*x+(2/5)*(f.1*g.2+f.2*g.1)*x^2+(2/7)*(f.2*g.2)*x^3
  have h := bandProduct_sound (b:=(p,p)) (rootBand_sound scale hs hx) (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
  change Real.sqrt (x:ℝ) * (p:ℝ) ∈ _ at h
  have e : sqrtAffinePrimitive f.1 f.2 g.1 g.2 x = Real.sqrt (x:ℝ)*(p:ℝ) := by
    unfold sqrtAffinePrimitive p
    push_cast
    ring
  rw [e]
  exact h

/-- Subtract the two primitive bounds with outward rounding, retaining
the sign of the integral. The scale controls the square-root resolution. -/
def commonCellBand (d : SectionSevenData) (k : ℕ) (positive : Bool) (i j : ℕ)
    (a b : ℚ) (scale : ℕ) : ℚ × ℚ :=
  let m := shiftSlope d positive
  let f := segmentCoeffs d.lowerNodes d.lowerValues i m (-(m*k))
  let g := segmentCoeffs d.upperNodes d.upperValues j 1 0
  let left := primitiveBand scale f g a
  let right := primitiveBand scale f g b
  (right.1-left.2,right.2-left.1)

/-- Executable rational checks connect requested endpoints to the actual
branch of the two archived interpolation windows. -/
theorem check_common_cell {d : SectionSevenData} (valid : d.admissible=true) (k : ℕ)
    (positive : Bool) (i j : ℕ) (a b lo hi : ℚ) (scale : ℕ) (hs : 0<scale)
    (ha : 0<a) (hab : a≤b)
    (hf : onSegment d.lowerNodes i (shiftSlope d positive*a-shiftSlope d positive*k)
      (shiftSlope d positive*b-shiftSlope d positive*k)) (hg : onSegment d.upperNodes j a b)
    (bounds : lo ≤ (commonCellBand d k positive i j a b scale).1 ∧
      (commonCellBand d k positive i j a b scale).2 ≤ hi) :
    (∫ y in Set.Icc (a:ℝ) (b:ℝ), modelBranch d k positive y) ∈ Set.Icc (lo:ℝ) (hi:ℝ) := by
  let m := shiftSlope d positive
  let f := segmentCoeffs d.lowerNodes d.lowerValues i m (-(m*k))
  let g := segmentCoeffs d.upperNodes d.upperValues j 1 0
  have l := primitiveBand_sound hs f g ha.le
  have r := primitiveBand_sound hs f g (ha.le.trans hab)
  have lower := Rat.cast_le (K:=ℝ) |>.mpr bounds.1
  have upper := Rat.cast_le (K:=ℝ) |>.mpr bounds.2
  rw [modelBranch_cell_integral valid k positive i j ha hab hf hg]
  change (lo:ℝ)≤(((primitiveBand scale f g b).1-(primitiveBand scale f g a).2:ℚ):ℝ) at lower
  change (((primitiveBand scale f g b).2-(primitiveBand scale f g a).1:ℚ):ℝ)≤hi at upper
  rw [Rat.cast_sub] at lower upper
  exact ⟨lower.trans (sub_le_sub r.1 l.2), (sub_le_sub r.2 l.1).trans upper⟩

end BandCollapse
