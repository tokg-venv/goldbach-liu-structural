import CertificateWindowMesh

/-! # Exact moments and enclosure rules on a certificate cell -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private theorem integral_sq_affine {a b : ℝ} (hab : a≤b) (c d : ℝ) :
    (∫ x in Set.Icc a b, (c+d*x)^2) =
      (b-a)/3 * ((c+d*a)^2 + (c+d*a)*(c+d*b) + (c+d*b)^2) := by
  let F := fun x : ℝ => c^2*x + (c*d)*x^2 + (d^2/3)*x^3
  have hd (x : ℝ) : HasDerivAt F ((c+d*x)^2) x := by
    dsimp [F]
    convert (((hasDerivAt_id x).const_mul (c^2)).add ((hasDerivAt_pow 2 x).const_mul (c*d))).add
      ((hasDerivAt_pow 3 x).const_mul (d^2/3)) using 1 <;> norm_num [Pi.add_def] ; ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; ring

/-- Stable endpoint expression for the integral of a squared affine
function, and its use with any bounded continuous weight. -/
theorem weighted_affine_square_bounds {a b l h : ℝ} (hab : a≤b) {W : ℝ → ℝ}
    (hw : ContinuousOn W (Set.Icc a b)) (hb : ∀ x ∈ Set.Icc a b, W x ∈ Set.Icc l h) (c d : ℝ) :
    let M := (b-a)/3*((c+d*a)^2+(c+d*a)*(c+d*b)+(c+d*b)^2)
    (∫ x in Set.Icc a b, W x*(c+d*x)^2) ∈ Set.Icc (l*M) (h*M) := by
  dsimp only
  rw [← integral_sq_affine hab c d, ← integral_const_mul,← integral_const_mul]
  have hsq : Continuous (fun x : ℝ => (c+d*x)^2) := by fun_prop
  have hI : IntegrableOn (fun x => W x * (c+d*x)^2) (Set.Icc a b) volume := (hw.mul hsq.continuousOn).integrableOn_compact isCompact_Icc
  exact ⟨setIntegral_mono_on ((continuous_const.mul hsq).continuousOn.integrableOn_compact isCompact_Icc)
      hI measurableSet_Icc (fun x hx => mul_le_mul_of_nonneg_right (hb x hx).1 (sq_nonneg _)),
    setIntegral_mono_on hI ((continuous_const.mul hsq).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc (fun x hx => mul_le_mul_of_nonneg_right (hb x hx).2 (sq_nonneg _))⟩

/-- The positive-scale factor κ(m) in the lower-window energy is increasing
for the paper's 0 ≤ α ≤ β. -/
theorem monotoneOn_certificate_weight {α β : ℝ} (ha : 0≤α) (hab : α≤β) :
    MonotoneOn (fun x : ℝ => x^(2*α)/(1+x^(-2*(β-α)))) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hn := Real.rpow_le_rpow hx.le hxy (by linarith : 0≤2*α)
  have hd := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith : -2*(β-α)≤0)
  exact div_le_div₀ (Real.rpow_nonneg hy.le _) hn
    (add_pos zero_lt_one (Real.rpow_pos_of_pos hy _)) (by linarith)

/-- The lower-window energy density on a physical cell has a two-sided
enclosure using only endpoint values of the weight and affine function. -/
theorem physical_cell_energy_enclosure {α β a b : ℝ} (hα : 0≤α) (hβ : α≤β)
    (ha : 0<a) (hab : a≤b) (c d : ℝ) :
    let W := fun m : ℝ => m^(2*α)/(1+m^(-2*(β-α)))
    let M := (b-a)/3*((c+d*a)^2+(c+d*a)*(c+d*b)+(c+d*b)^2)
    (∫ m in Set.Icc a b, W m*(c+d*m)^2) ∈ Set.Icc (W a*M) (W b*M) := by
  have hpos (u : ℝ) (h : u ∈ Set.Icc a b) : 0<u := ha.trans_le h.1
  apply weighted_affine_square_bounds hab
  · apply ContinuousOn.div
    · exact continuousOn_id.rpow_const fun u hu => Or.inl (hpos u hu).ne'
    · exact continuousOn_const.add (continuousOn_id.rpow_const fun u hu => Or.inl (hpos u hu).ne')
    · exact fun u hu => (add_pos zero_lt_one (Real.rpow_pos_of_pos (hpos u hu) _)).ne'
  · intro u hu
    have hm := monotoneOn_certificate_weight hα hβ
    exact ⟨hm ha (hpos u hu) hu.1, hm (hpos u hu) (ha.trans_le hab) hu.2⟩

/-- The upper-window cell energy integrates the cubic factor exactly.
Only the increasing scale weight needs to be enclosed at the endpoints. -/
theorem upper_cell_energy_enclosure {N α β a b : ℝ} (hN : 0<N) (hα : 0≤α) (hβ : α≤β)
    (ha : 0<a) (hab : a≤b) :
    let W := fun u : ℝ => (N*u)^(2*α)/(1+(N*u)^(-2*(β-α)))
    (∫ u in Set.Icc a b, W u*u^3) ∈ Set.Icc
      (W a*((b^4-a^4)/4)) (W b*((b^4-a^4)/4)) := by
  let W := fun u : ℝ => (N*u)^(2*α)/(1+(N*u)^(-2*(β-α)))
  have hc : ContinuousOn W (Set.Icc a b) := by
    have hpos (u : ℝ) (hu : u ∈ Set.Icc a b) : 0<N*u := mul_pos hN (ha.trans_le hu.1)
    have hx : ContinuousOn (fun u : ℝ => N*u) (Set.Icc a b) := (continuous_const.mul continuous_id).continuousOn
    exact (hx.rpow_const (fun u hu => Or.inl (hpos u hu).ne')).div
      (continuousOn_const.add (hx.rpow_const (fun u hu => Or.inl (hpos u hu).ne')))
      (fun u hu => (add_pos zero_lt_one (Real.rpow_pos_of_pos (hpos u hu) _)).ne')
  have mono (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : x≤y) : W x ≤ W y :=
    monotoneOn_certificate_weight hα hβ (mul_pos hN hx) (mul_pos hN hy) (mul_le_mul_of_nonneg_left h hN.le)
  have i3 : (∫ u in Set.Icc a b, u^3) = (b^4-a^4)/4 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,integral_pow]
    norm_num
  change (∫ u in Set.Icc a b, W u*u^3) ∈ Set.Icc (W a*_) (W b*_)
  rw [← i3,← integral_const_mul,← integral_const_mul]
  have h3 : Continuous (fun u : ℝ => u^3) := by fun_prop
  have hI : IntegrableOn (fun u => W u*u^3) (Set.Icc a b) volume :=
    (hc.mul h3.continuousOn).integrableOn_compact isCompact_Icc
  exact ⟨setIntegral_mono_on ((continuous_const.mul h3).continuousOn.integrableOn_compact isCompact_Icc) hI
      measurableSet_Icc (fun u hu => mul_le_mul_of_nonneg_right (mono a u ha (ha.trans_le hu.1) hu.1) (pow_nonneg (ha.le.trans hu.1) 3)),
    setIntegral_mono_on hI ((continuous_const.mul h3).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc (fun u hu => mul_le_mul_of_nonneg_right (mono u b (ha.trans_le hu.1) (ha.trans_le hab) hu.2) (pow_nonneg (ha.le.trans hu.1) 3))⟩

/-- Exact antiderivative of sqrt(x) times two affine functions. The
parameters specify their intercepts and slopes in the integration variable. -/
def sqrtAffinePrimitive (c d e f x : ℝ) : ℝ :=
  Real.sqrt x * ((2/3)*(c*e)*x + (2/5)*(c*f+d*e)*x^2 + (2/7)*(d*f)*x^3)

/-- No quadrature error occurs on a positive common interpolation cell
when the original square-root window is used in the model term. -/
theorem integral_sqrt_affine_product {a b : ℝ} (ha : 0<a) (hab : a≤b) (c d e f : ℝ) :
    (∫ x in Set.Icc a b, Real.sqrt x*(c+d*x)*(e+f*x)) =
      sqrtAffinePrimitive c d e f b - sqrtAffinePrimitive c d e f a := by
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt (sqrtAffinePrimitive c d e f)
      (Real.sqrt x*(c+d*x)*(e+f*x)) x := by
    have hp := (((hasDerivAt_id x).const_mul ((2/3)*(c*e))).add
      ((hasDerivAt_pow 2 x).const_mul ((2/5)*(c*f+d*e)))).add
      ((hasDerivAt_pow 3 x).const_mul ((2/7)*(d*f)))
    apply ((Real.hasDerivAt_sqrt hx.ne').mul hp).congr_deriv
    have hs := Real.sq_sqrt hx.le
    have hr := (Real.sqrt_pos.mpr hx).ne'
    simp only [Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    generalize Real.sqrt x = r at hs hr ⊢
    rw [← hs]
    field_simp; ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hd x (ha.trans_le hx.1)
  exact Continuous.intervalIntegrable (by fun_prop) _ _

end BandCollapse
