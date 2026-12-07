import CertificateEnergySums
import CertificateWeightInterpolation
import CertificateBernsteinMoments

/-! # Energy of a physical subcell with affine weight bounds -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- Physical profile appearing in the lower-window energy on a single nodal segment. -/
def lowerSegmentProfile (d : SectionSevenData) (i : ℕ) (x : ℝ) : ℝ :=
  let a : ℝ := d.lowerNodes.val i
  let b : ℝ := d.lowerNodes.val (i+1)
  let v : ℝ := d.lowerValues.val i
  let w : ℝ := d.lowerValues.val (i+1)
  (v-(w-v)/(b-a)*(a+x))/2

/-- Integrate the profile of segment i on physical coordinates y through z. -/
def lowerSegmentEnergy (d : SectionSevenData) (α : ℝ) (i : ℕ) (y z : ℝ) : ℝ :=
  ∫ x in y..z, x^(2*α)/(1+x^(-2*((1/8:ℝ)-α)))*(lowerSegmentProfile d i x)^2

/-- The complete segment gives precisely the existing mass used in the energy sum. -/
theorem lowerSegmentEnergy_full (d : SectionSevenData) (α : ℝ) (i : ℕ)
    (order : d.lowerNodes.val i ≤ d.lowerNodes.val (i+1)) :
    lowerSegmentEnergy d α i (d.lowerNodes.val i) (d.lowerNodes.val (i+1)) = d.cellMass α true i := by
  unfold lowerSegmentEnergy
  rw [intervalIntegral.integral_of_le (Rat.cast_le.mpr order),←integral_Icc_eq_integral_Ioc]
  rfl

/-- Splitting at another positive physical coordinate preserves the mass. -/
theorem lowerSegmentEnergy_add (d : SectionSevenData) (α : ℝ) (i : ℕ)
    {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    lowerSegmentEnergy d α i x y + lowerSegmentEnergy d α i y z = lowerSegmentEnergy d α i x z := by
  have cont : ContinuousOn (fun m : ℝ => m^(2*α)/(1+m^(-2*((1/8:ℝ)-α)))*
      (lowerSegmentProfile d i m)^2) (Set.Ioi 0) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.div
      · exact continuousOn_id.rpow_const fun _ h => Or.inl (ne_of_gt h)
      · exact continuousOn_const.add (continuousOn_id.rpow_const fun _ h => Or.inl (ne_of_gt h))
      · intro m hm
        exact (add_pos zero_lt_one (Real.rpow_pos_of_pos hm _)).ne'
    · dsimp [lowerSegmentProfile]
      fun_prop
  have integ {a b : ℝ} (ha : 0<a) (hb : 0<b) :=
    (cont.mono (show Set.uIcc a b ⊆ Set.Ioi 0 from
      fun _ h => (lt_min ha hb).trans_le h.1)).intervalIntegrable (μ:=volume)
  exact intervalIntegral.integral_add_adjacent_intervals (integ hx hy) (integ hy hz)

/-- Exact rational moments use both endpoint samples of the physical profile. -/
def lowerSegmentMoment (d : SectionSevenData) (i : ℕ) (y z p q : ℚ) : ℚ :=
  let a := d.lowerNodes.val i
  let b := d.lowerNodes.val (i+1)
  let v := d.lowerValues.val i
  let w := d.lowerValues.val (i+1)
  let value := fun x => (v-(w-v)/(b-a)*(a+x))/2
  let l := value y
  let r := value z
  (z-y)*(p*((l+r)^2+2*l^2)+q*((l+r)^2+2*r^2))/12

/-- Only the weight needs an enclosure. The squared profile is integrated
exactly against each affine weight bound, including when it changes sign. -/
theorem lowerSegmentEnergy_enclose (d : SectionSevenData) (α : ℝ) (i : ℕ) {y z p q P Q : ℚ}
    (hy : 0<y) (hyz : y≤z)
    (bounds : ∀ t ∈ Set.Icc (0:ℝ) 1,
      geometricWeight (2*α) (1/4) (cellChord (y:ℝ) z t) ∈
        Set.Icc (cellChord (p:ℝ) q t) (cellChord (P:ℝ) Q t)) :
    lowerSegmentEnergy d α i y z ∈ Set.Icc (lowerSegmentMoment d i y z p q:ℝ)
      (lowerSegmentMoment d i y z P Q:ℝ) := by
  let x := cellChord (y:ℝ) z
  let V := lowerSegmentProfile d i
  let W := fun t : ℝ => (x t)^(2*α)/(1+(x t)^(-2*((1/8:ℝ)-α)))
  have pos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0<x t := by
    have ay := Rat.cast_pos (K:=ℝ) |>.mpr hy
    have az := Rat.cast_le (K:=ℝ) |>.mpr hyz
    dsimp [x,cellChord]
    nlinarith only [ay,mul_nonneg ht.1 (sub_nonneg.mpr az)]
  have cx : Continuous x := by
    change Continuous (fun t : ℝ => (1-t)*(y:ℝ)+t*(z:ℝ))
    fun_prop
  have cw : ContinuousOn W (Set.Icc (0:ℝ) 1) :=
    (cx.continuousOn.rpow_const (fun t ht => Or.inl (pos t ht).ne')).div
      (continuousOn_const.add (cx.continuousOn.rpow_const (fun t ht => Or.inl (pos t ht).ne')))
      (fun t ht => (add_pos zero_lt_one (Real.rpow_pos_of_pos (pos t ht) _)).ne')
  have val (t : ℝ) : V (x t)=cellChord (V y) (V z) t := by
    dsimp [V,x,lowerSegmentProfile,cellChord]; ring
  have inter (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      W t ∈ Set.Icc (cellChord (p:ℝ) q t) (cellChord (P:ℝ) Q t) := by
    have hb := bounds t ht
    rw [show (1/4:ℝ)=2*(1/8) by norm_num,geometricWeight_eq_certificate (pos t ht)] at hb
    exact hb
  let f := fun m : ℝ => m^(2*α)/(1+m^(-2*((1/8:ℝ)-α)))*(V m)^2
  let H := fun t : ℝ => (cellChord (V y) (V z) t)^2
  have ch : Continuous H := by dsimp [H,cellChord]; fun_prop
  have wInt := (cw.mul ch.continuousOn).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have cInt (s t : ℝ) : IntervalIntegrable (fun j => cellChord s t j * H j) volume 0 1 :=
    Continuous.intervalIntegrable (by dsimp [cellChord]; fun_prop) _ _
  have lower := intervalIntegral.integral_mono_on zero_le_one (cInt p q) wInt
    (fun t ht => mul_le_mul_of_nonneg_right (inter t ht).1 (sq_nonneg _))
  have upper := intervalIntegral.integral_mono_on zero_le_one wInt (cInt P Q)
    (fun t ht => mul_le_mul_of_nonneg_right (inter t ht).2 (sq_nonneg _))
  have scale := sub_nonneg.mpr (Rat.cast_le (K:=ℝ) |>.mpr hyz)
  have transf : lowerSegmentEnergy d α i y z =
      ((z:ℝ)-y) * ∫ t in (0:ℝ)..1, W t*H t := by
    change (∫ m in (y:ℝ)..(z:ℝ),f m) = _
    have changeVar := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) f ((z:ℝ)-y) (y:ℝ)
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at changeVar
    rw [← changeVar]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    have coord : ((z:ℝ)-y)*t+y=x t := by dsimp [x,cellChord]; ring
    dsimp only
    rw [coord]
    dsimp only [f,W,H]
    rw [val]
  have exactMoment (l r : ℚ) : ((z:ℝ)-y)*(∫ t in (0:ℝ)..1,cellChord (l:ℝ) r t*H t) =
      (lowerSegmentMoment d i y z l r:ℝ) := by
    dsimp only [H,cellChord]
    simp only [pow_two]
    have pol := unit_three_affine_moment (l:ℝ) r (V y) (V z) (V y) (V z)
    simp only [mul_assoc] at pol
    rw [pol]
    unfold lowerSegmentMoment
    push_cast
    dsimp [V,lowerSegmentProfile]
    ring
  rw [transf,←exactMoment p q,←exactMoment P Q]
  exact ⟨mul_le_mul_of_nonneg_left lower scale,mul_le_mul_of_nonneg_left upper scale⟩

end BandCollapse
