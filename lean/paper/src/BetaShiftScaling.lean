import BetaIdentity

/-! # Reusing the Beta integral for a family of positive displacements -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- In the convergence region the shifted improper integral is absolutely
integrable. Nonvanishing of its Beta value rules out the default zero that
the Bochner integral assigns to nonintegrable functions. -/
theorem integrableOn_beta_shift {s z : ℂ} {h : ℝ} (hh : 0<h)
    (hs : s.re<1/2) (hw : 0<(s+z).re) :
    IntegrableOn (fun x : ℝ =>
      (x:ℂ)^(-(1/2)-s)*((x+h:ℝ):ℂ)^(-(1/2)-z)) (Set.Ioi 0) := by
  have hu : 0<((1/2:ℂ)-s).re := by
    rw [Complex.sub_re]
    norm_num at *
    linarith
  apply Integrable.of_integral_ne_zero
  rw [beta_identity_first_improper hh,Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hw]
  apply mul_ne_zero
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hh.ne'))
  · exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hu) (Complex.Gamma_ne_zero_of_re_pos hw))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.add_re] using add_pos hu hw))

private theorem shift_min_rpow {a b x : ℝ} (ha : 0<a) (left : a≤x) (right : x≤b) (v : ℝ) :
    min (a^v) (b^v) ≤ x^v := by
  rcases le_total 0 v with sign|sign
  · exact (min_le_left ..).trans (Real.rpow_le_rpow ha.le left sign)
  · exact (min_le_right ..).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le left) right sign)

/-- The conditions are sharp for the actual improper integral. At zero its
norm is comparable to x^(-1/2-Re s), and at infinity to x^(-1-Re(s+z)). -/
theorem integrableOn_beta_shift_iff {s z : ℂ} {h : ℝ} (hh : 0<h) :
    IntegrableOn (fun x : ℝ =>
      (x:ℂ)^(-(1/2)-s)*((x+h:ℝ):ℂ)^(-(1/2)-z)) (Set.Ioi 0) ↔
      s.re<1/2 ∧ 0<(s+z).re := by
  refine ⟨?_,fun hz => integrableOn_beta_shift hh hz.1 hz.2⟩
  intro H
  let p : ℝ := -(1/2)-s.re
  let q : ℝ := -(1/2)-z.re
  let F := fun x : ℝ => (x:ℂ)^(-(1/2)-s)*((x+h:ℝ):ℂ)^(-(1/2)-z)
  have normF (x : ℝ) (hx : 0<x) : ‖F x‖=x^p*(x+h)^q := by
    simp only [F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_cpow_eq_rpow_re_of_pos (add_pos hx hh)]
    congr 2 <;> dsimp [p,q] <;> norm_num
  have dominate {T : Set ℝ} (hm : MeasurableSet T) (sub : T ⊆ Set.Ioi 0)
      {e C : ℝ} (hC : 0<C) (lower : ∀ x∈T, x^e*C ≤ ‖F x‖) :
      IntegrableOn (fun x : ℝ => x^e) T := by
    have bound : IntegrableOn (fun x : ℝ => C⁻¹*‖F x‖) T :=
      ((H.mono_set sub).norm).const_mul _
    apply bound.mono' (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun x : ℝ => x^e))
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (sub hx) e),←div_eq_inv_mul]
    exact (le_div_iff₀ hC).mpr (lower x hx)
  have near : IntegrableOn (fun x : ℝ => x^p) (Set.Ioo 0 h) := by
    let c := min (h^q) ((h+h)^q)
    apply dominate measurableSet_Ioo Set.Ioo_subset_Ioi_self (C:=c)
      (lt_min (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos (add_pos hh hh) _))
    intro x hx
    rw [normF x hx.1]
    exact mul_le_mul_of_nonneg_left (shift_min_rpow hh (le_add_of_nonneg_left hx.1.le)
      (add_le_add_left hx.2.le h) q) (Real.rpow_nonneg hx.1.le _)
  have far : IntegrableOn (fun x : ℝ => x^(p+q)) (Set.Ioi h) := by
    apply dominate measurableSet_Ioi (Set.Ioi_subset_Ioi hh.le) (C:=min ((1:ℝ)^q) ((2:ℝ)^q))
      (lt_min (Real.rpow_pos_of_pos one_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
    intro x hx
    have xp := hh.trans hx
    have a : 1≤(x+h)/x := (one_le_div xp).mpr (by linarith)
    have b : (x+h)/x≤2 := (div_le_iff₀ xp).mpr (by linarith [show h<x from hx])
    have lower := shift_min_rpow zero_lt_one a b q
    rw [normF x xp,←show x*((x+h)/x)=x+h by field_simp,Real.mul_rpow xp.le (le_trans zero_le_one a),
      Real.rpow_add xp]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left lower (mul_nonneg (Real.rpow_nonneg xp.le p) (Real.rpow_nonneg xp.le q))
  have hp := (intervalIntegral.integrableOn_Ioo_rpow_iff hh).mp near
  have hw := (integrableOn_Ioi_rpow_iff hh).mp far
  dsimp only [p,q] at hp hw
  rw [Complex.add_re]
  constructor <;> linarith

/-- Once the integral for h is known, replacing h by r*h costs a single
complex power. This identity also covers the branch with s,z exchanged. -/
theorem beta_improper_rescale {s z : ℂ} {h r : ℝ} (hh : 0<h) (hr : 0<r) :
    (∫ x in Set.Ioi (0:ℝ), (x:ℂ)^(-(1/2)-s)*((x+r*h:ℝ):ℂ)^(-(1/2)-z)) =
      (r:ℂ)^(-(s+z)) * ∫ x in Set.Ioi (0:ℝ), (x:ℂ)^(-(1/2)-s)*((x+h:ℝ):ℂ)^(-(1/2)-z) := by
  rw [beta_identity_first_improper (mul_pos hr hh),beta_identity_first_improper hh,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hr.le hh.le,mul_assoc]

/-- The third Beta identity in (4.2) has the same displacement factor,
although the integration interval changes with h. -/
theorem beta_segment_rescale {s z : ℂ} {h r : ℝ} (hh : 0<h) (hr : 0<r) :
    (∫ x in (0:ℝ)..r*h, (x:ℂ)^(-(1/2)-s)*(((r*h:ℝ):ℂ)-x)^(-(1/2)-z)) =
      (r:ℂ)^(-(s+z)) * ∫ x in (0:ℝ)..h, (x:ℂ)^(-(1/2)-s)*((h:ℂ)-x)^(-(1/2)-z) := by
  rw [beta_identity_third (mul_pos hr hh),beta_identity_third hh,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hr.le hh.le,mul_assoc]


/-- Cache a single Beta value for a finite collection of positive shifts and
arbitrary complex coefficients. -/
theorem beta_improper_weighted_shifts {ι : Type*} (A : Finset ι) (h : ι → ℝ) (v : ι → ℂ)
    (s z : ℂ) (positive : ∀ i ∈ A, 0<h i) :
    (∑ i ∈ A, v i * ∫ x in Set.Ioi (0:ℝ), (x:ℂ)^(-(1/2)-s)*((x+h i:ℝ):ℂ)^(-(1/2)-z)) =
      (∑ i ∈ A, v i*(h i:ℂ)^(-(s+z))) * Complex.betaIntegral (1/2-s) (s+z) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [beta_identity_first_improper (positive i hi),mul_assoc]

end BandCollapse
