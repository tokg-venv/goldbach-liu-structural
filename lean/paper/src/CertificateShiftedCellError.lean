import CertificateBernsteinMoments

/-! # Rounded square-root quadrature on a common interpolation cell -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- Linear interpolation in the unit coordinate of a common mesh cell. -/
def cellChord (a b t : ℝ) : ℝ := (1-t)*a+t*b

private theorem chord_bound {a b u t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (ha : |a| ≤ u) (hb : |b| ≤ u) : |cellChord a b t| ≤ u := by
  calc
    _ ≤ |(1-t)*a|+|t*b| := abs_add_le ..
    _ = (1-t)*|a|+t*|b| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    _ ≤ (1-t)*u+t*u := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb ht.1)
    _ = _ := by ring

private theorem chord_rounded {a b l r t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc l (l+1)) (hb : b ∈ Set.Icc r (r+1)) :
    cellChord a b t - cellChord l r t ∈ Set.Icc 0 1 := by
  have bound := add_le_add (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb.2 ht.1)
  have low := add_le_add (mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb.1 ht.1)
  constructor <;> dsimp [cellChord] <;> linarith

/-- The true square root lies within the outward error used by the integer
checker when the two endpoint square roots have been rounded down. -/
theorem rounded_sqrt_cell_error {a b l r t : ℝ} (hab : a ≤ b) (hl : 0 < l)
    (ha : Real.sqrt a ∈ Set.Icc l (l+1)) (hb : Real.sqrt b ∈ Set.Icc r (r+1))
    (ht : t ∈ Set.Icc 0 1) :
    Real.sqrt (cellChord a b t)-cellChord l r t ∈ Set.Icc 0 (1+(r+1-l)^2/(8*l)) := by
  have hsa := hl.trans_le ha.1
  have ax := Real.sqrt_pos.mp hsa
  have gap := sqrt_chord_error ax hab ht
  have terr := chord_rounded ht ha hb
  change 0 ≤ Real.sqrt (cellChord a b t)-cellChord (Real.sqrt a) (Real.sqrt b) t ∧
    Real.sqrt (cellChord a b t)-cellChord (Real.sqrt a) (Real.sqrt b) t ≤ _ at gap
  have comp : 0 ≤ Real.sqrt b-Real.sqrt a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
  have widen := sub_le_sub hb.2 ha.1
  have sq := pow_le_pow_left₀ comp widen 2
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg (r+1-l)) (by positivity : 0<8*l)
    (mul_le_mul_of_nonneg_left ha.1 (by norm_num : (0:ℝ)≤8))
  have err := (div_le_div_of_nonneg_right sq (by positivity : 0≤8*Real.sqrt a)).trans hdiv
  constructor <;> linarith only [gap.1, gap.2, terr.1, terr.2, err]

private theorem rounded_product_error {x y u v F G : ℝ} (hx : |x-u|≤1) (hy : |y-v|≤1)
    (hu : |u|≤F) (hv : |v|≤G) : |x*y-u*v| ≤ F+G+1 := by
  have yb : |y| ≤ G+1 := by
    calc |y| = |v+(y-v)| := by ring_nf
         _ ≤ _ := abs_add_le ..
         _ ≤ _ := add_le_add hv hy
  calc
    _ = |(x-u)*y+u*(y-v)| := by ring_nf
    _ ≤ _ := abs_add_le ..
    _ = |x-u| * |y|+|u| * |y-v| := by rw [abs_mul,abs_mul]
    _ ≤ 1*(G+1)+F*1 := add_le_add (mul_le_mul hx yb (abs_nonneg _) (by norm_num))
      (mul_le_mul hu hy (abs_nonneg _) ((abs_nonneg _).trans hu))
    _ = _ := by ring

/-- The signed model integral on one unit-coordinate cell, with both window
samples and both square roots rounded down to the integer grid. The right
side is the error numerator from the archived checker divided by twelve. -/
theorem shifted_cell_enclosure {a b l r f₀ f₁ g₀ g₁ u v w z E : ℝ}
    (hab : a≤b) (hl : 0<l) (hr : 0≤r)
    (ha : Real.sqrt a ∈ Set.Icc l (l+1)) (hb : Real.sqrt b ∈ Set.Icc r (r+1))
    (hf₀ : f₀ ∈ Set.Icc u (u+1)) (hf₁ : f₁ ∈ Set.Icc v (v+1))
    (hg₀ : g₀ ∈ Set.Icc w (w+1)) (hg₁ : g₁ ∈ Set.Icc z (z+1))
    (hE : 1+(r+1-l)^2/(8*l) ≤ E) :
    let F := max |u| |v|
    let G := max |w| |z|
    |(∫ t in (0:ℝ)..1, Real.sqrt (cellChord a b t)*cellChord f₀ f₁ t*cellChord g₀ g₁ t) -
      (l*((u+v)*(w+z)+2*u*w)+r*((u+v)*(w+z)+2*v*z))/12| ≤
      (6*(l+r)*(F+G+1)+12*E*(F+1)*(G+1))/12 := by
  let F := max |u| |v|
  let G := max |w| |z|
  let T := fun t => Real.sqrt (cellChord a b t)*cellChord f₀ f₁ t*cellChord g₀ g₁ t
  let P := fun t => cellChord l r t*cellChord u v t*cellChord w z t
  let D := fun t => cellChord l r t*(F+G+1)+E*(F+1)*(G+1)
  have hT : Continuous T := by dsimp [T,cellChord]; fun_prop
  have hP : Continuous P := by dsimp [P,cellChord]; fun_prop
  have hD : Continuous D := by dsimp [D,cellChord]; fun_prop
  have box {j k j' k' t : ℝ} (ht : t ∈ Set.Icc 0 1) (hj : j ∈ Set.Icc j' (j'+1)) (hk : k ∈ Set.Icc k' (k'+1)) :
      |cellChord j k t - cellChord j' k' t| ≤ 1 ∧ |cellChord j k t| ≤ max |j'| |k'|+1 := by
    have e := chord_rounded ht hj hk
    have h := (abs_of_nonneg e.1).trans_le e.2
    refine ⟨h,?_⟩
    calc _ = |cellChord j' k' t + (cellChord j k t - cellChord j' k' t)| := by ring_nf
         _ ≤ _ := abs_add_le ..
         _ ≤ _ := add_le_add (chord_bound ht (le_max_left ..) (le_max_right ..)) h
  have bound (t : ℝ) (ht : t ∈ Set.Icc 0 1) : |T t-P t| ≤ D t := by
    have er := rounded_sqrt_cell_error hab hl ha hb ht
    have ef := box ht hf₀ hf₁
    have eg := box ht hg₀ hg₁
    have efg := rounded_product_error ef.1 eg.1 (chord_bound ht (le_max_left ..) (le_max_right ..))
      (chord_bound ht (le_max_left ..) (le_max_right ..))
    have non : 0 ≤ cellChord l r t := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hl.le) (mul_nonneg ht.1 hr)
    have er' := (abs_of_nonneg er.1).trans_le (er.2.trans hE)
    have Epos := (abs_nonneg _).trans er'
    let R := Real.sqrt (cellChord a b t)
    let L := cellChord l r t
    let f := cellChord f₀ f₁ t
    let g := cellChord g₀ g₁ t
    let p := cellChord u v t
    let q := cellChord w z t
    calc
      _ = |L*(f*g-p*q)+(R-L)*f*g| := by change |R*f*g-L*p*q|=_; ring_nf
      _ ≤ _ := abs_add_le ..
      _ = L*|f*g-p*q|+|R-L| * |f| * |g| := by rw [abs_mul,abs_of_nonneg non,abs_mul,abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left efg non)
        (mul_le_mul (mul_le_mul er' ef.2 (abs_nonneg _) Epos) eg.2 (abs_nonneg _)
          (mul_nonneg Epos ((abs_nonneg _).trans ef.2)))
  have center : (∫ t in (0:ℝ)..1, P t) = _ := unit_three_affine_moment l r u v w z
  rw [← center, ← intervalIntegral.integral_sub (hT.intervalIntegrable ..) (hP.intervalIntegrable ..)]
  have mono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    ((hT.sub hP).abs.intervalIntegrable (μ:=volume) 0 1) (hD.intervalIntegrable 0 1) bound
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans (mono.trans ?_)
  have intD : (∫ t in (0:ℝ)..1, D t) =
      (∫ t in (0:ℝ)..1, ((1-t)*(l*(F+G+1)+E*(F+1)*(G+1))+t*(r*(F+G+1)+E*(F+1)*(G+1)))*((1-t)*1+t*1)*((1-t)*1+t*1)) := by
    apply intervalIntegral.integral_congr
    intro t _; dsimp [D,cellChord]; ring
  rw [intD,unit_three_affine_moment]
  change _ ≤ (6*(l+r)*(F+G+1)+12*E*(F+1)*(G+1))/12
  exact (by ring : _ = _).le

end BandCollapse
