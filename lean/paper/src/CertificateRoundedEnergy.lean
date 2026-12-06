import CertificateShiftedCellError

/-! # Energy enclosures with rounded endpoint samples -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private theorem square_roundoff {x a e : ℝ} (h : |x-a| ≤ e) :
    |x^2-a^2| ≤ e*(2*|a|+e) := by
  have extra : |x+a| ≤ 2*|a|+e := by
    calc
      _ = |a+a+(x-a)| := by ring_nf
      _ ≤ |a+a|+|x-a| := abs_add_le ..
      _ ≤ (|a|+|a|)+e := add_le_add (abs_add_le ..) h
      _ = _ := by ring
  rw [show x^2-a^2=(x-a)*(x+a) by ring,abs_mul]
  exact mul_le_mul h extra (abs_nonneg _) ((abs_nonneg _).trans h)

private def sqMoment (a b : ℝ) := 2*a^2+(a+b)^2
private def sqError (a b : ℝ) := 2*(2*|a|+1)+4*|a+b|+4

private theorem rounded_sq_moment {x y a b : ℝ} (hx : x ∈ Set.Icc a (a+1)) (hy : y ∈ Set.Icc b (b+1)) :
    sqMoment x y ∈ Set.Icc (max 0 (sqMoment a b-sqError a b)) (sqMoment a b+sqError a b) := by
  have e1 : |x-a|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
  have e2 : |(x+y)-(a+b)|≤2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (add_le_add hx.1 hy.1))]
    linarith [hx.2,hy.2]
  have h := square_roundoff e1
  have k := square_roundoff e2
  rw [abs_le] at h k
  dsimp [sqMoment,sqError]
  refine ⟨max_le (by positivity) ?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

/-- Squared affine lower-window energy between two affine weight bounds.
The lower endpoint is clipped at zero after integer endpoint rounding. -/
theorem rounded_lower_energy_cell {W : ℝ → ℝ} {p q P Q x y a b : ℝ}
    (cw : ContinuousOn W (Set.Icc 0 1))
    (hw : ∀ t ∈ Set.Icc 0 1, W t ∈ Set.Icc (cellChord p q t) (cellChord P Q t))
    (hp : 0≤p) (hq : 0≤q) (hP : 0≤P) (hQ : 0≤Q)
    (hx : x ∈ Set.Icc a (a+1)) (hy : y ∈ Set.Icc b (b+1)) :
    let L := 2*a^2+(a+b)^2
    let R := 2*b^2+(a+b)^2
    let dL := 2*(2*|a|+1)+4*|a+b|+4
    let dR := 2*(2*|b|+1)+4*|a+b|+4
    (∫ t in (0:ℝ)..1, W t*(cellChord x y t)^2) ∈
      Set.Icc ((p*max 0 (L-dL)+q*max 0 (R-dR))/12) ((P*(L+dL)+Q*(R+dR))/12) := by
  have h0 : (0:ℝ)≤1 := zero_le_one
  have cf : Continuous (fun t => (cellChord x y t)^2) := by dsimp [cellChord]; fun_prop
  have c (p q : ℝ) : Continuous (fun t => cellChord p q t*(cellChord x y t)^2) := by dsimp [cellChord]; fun_prop
  have iw : IntervalIntegrable (fun t => W t*(cellChord x y t)^2) volume 0 1 := (cw.mul cf.continuousOn).intervalIntegrable_of_Icc (μ:=volume) h0
  have lower := intervalIntegral.integral_mono_on h0 ((c p q).intervalIntegrable ..) iw
    (fun t ht => mul_le_mul_of_nonneg_right (hw t ht).1 (sq_nonneg (cellChord x y t)))
  have upper := intervalIntegral.integral_mono_on h0 iw ((c P Q).intervalIntegrable ..)
    (fun t ht => mul_le_mul_of_nonneg_right (hw t ht).2 (sq_nonneg (cellChord x y t)))
  have eval (i j : ℝ) : (∫ t in (0:ℝ)..1, cellChord i j t*(cellChord x y t)^2) =
      (i*sqMoment x y+j*sqMoment y x)/12 := by
    calc
      _ = _ := by simpa only [cellChord,pow_two,mul_assoc] using unit_three_affine_moment i j x y x y
      _ = _ := by dsimp [sqMoment]; ring
  rw [eval] at lower upper
  have le := rounded_sq_moment hx hy
  have re := rounded_sq_moment hy hx
  have left := add_le_add (mul_le_mul_of_nonneg_left le.1 hp) (mul_le_mul_of_nonneg_left re.1 hq)
  have right := add_le_add (mul_le_mul_of_nonneg_left le.2 hP) (mul_le_mul_of_nonneg_left re.2 hQ)
  dsimp only
  simpa only [Set.mem_Icc,sqMoment,sqError,add_comm b a] using
    And.intro ((div_le_div_of_nonneg_right left (by norm_num : (0:ℝ)≤12)).trans lower)
      (upper.trans (div_le_div_of_nonneg_right right (by norm_num : (0:ℝ)≤12)))

/-- Cubic moment of the physical coordinate used for the upper-window
derivative energy between affine endpoint bounds on its weight. -/
theorem bounded_upper_energy_cell {W : ℝ → ℝ} {p q P Q a b : ℝ}
    (cw : ContinuousOn W (Set.Icc 0 1)) (ha : 0≤a) (hb : 0≤b)
    (hw : ∀ t ∈ Set.Icc 0 1, W t ∈ Set.Icc (cellChord p q t) (cellChord P Q t)) :
    let L := (a+b)*(a^2+b^2)+3*a^3+2*a^2*b+a*b^2
    let R := (a+b)*(a^2+b^2)+a^2*b+2*a*b^2+3*b^3
    (∫ t in (0:ℝ)..1, W t*(cellChord a b t)^3) ∈ Set.Icc ((p*L+q*R)/20) ((P*L+Q*R)/20) := by
  have f (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0≤(cellChord a b t)^3 :=
    pow_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)) _
  have h0 : (0:ℝ)≤1 := zero_le_one
  have cf : Continuous (fun t => (cellChord a b t)^3) := by dsimp [cellChord]; fun_prop
  have c (p q : ℝ) : Continuous (fun t => cellChord p q t*(cellChord a b t)^3) := by dsimp [cellChord]; fun_prop
  have iw : IntervalIntegrable (fun t => W t*(cellChord a b t)^3) volume 0 1 := (cw.mul cf.continuousOn).intervalIntegrable_of_Icc (μ:=volume) h0
  have lo := intervalIntegral.integral_mono_on h0 ((c p q).intervalIntegrable ..) iw
    (fun t ht => mul_le_mul_of_nonneg_right (hw t ht).1 (f t ht))
  have hi := intervalIntegral.integral_mono_on h0 iw ((c P Q).intervalIntegrable ..)
    (fun t ht => mul_le_mul_of_nonneg_right (hw t ht).2 (f t ht))
  dsimp only [cellChord]
  dsimp only [cellChord] at lo hi
  rw [unit_affine_cubic_moment] at lo hi
  constructor
  · convert lo using 1
    ring
  · convert hi using 1
    ring
end BandCollapse
