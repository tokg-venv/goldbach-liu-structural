import HexagonPrimorialDensity
import HexagonBuchstab

/-! # Quantitative scales of the dyadic primorial progression -/
set_option autoImplicit false
noncomputable section
open Set Filter
namespace BandCollapse

private theorem power_ratio_zero {a b : ℝ} (h : a<b) :
    Tendsto (fun x : ℝ => x^a/x^b) atTop (nhds 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [neg_sub,Real.rpow_sub hx]

/-- An exponential in y^d, even after multiplication by any fixed power
and constant, is negligible compared with exp(y^e) for 0<d<e. -/
private theorem log_primorial_majorant {d e : ℝ} (dp : 0<d) (de : d<e)
    (A B K : ℝ) :
    ∀ᶠ y : ℝ in atTop, A*y^d+B*Real.log y+K ≤ y^e := by
  have ep := dp.trans de
  have r := (power_ratio_zero de).const_mul A
  have l := (isLittleO_log_rpow_atTop ep).tendsto_div_nhds_zero.const_mul B
  have k : Tendsto (fun y : ℝ => K/y^e) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ep)
  have s := (r.add l).add k
  simp only [mul_zero,add_zero] at s
  have eventual := s.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventual,eventually_gt_atTop (0:ℝ)] with y small yp
  change A*(y^d/y^e)+B*(Real.log y/y^e)+K/y^e<1 at small
  apply le_of_lt
  apply (div_lt_one (Real.rpow_pos_of_pos yp e)).mp
  convert small using 1; ring

/-- Subexponential growth of powers of the actual full primorial, including
any fixed logarithmic factors, at the scale of the desired density. -/
theorem hexagon_primorial_dyadic_density_scale {d ε : ℝ} (dp : 0<d) (de : d<ε)
    (p : ℕ) (B K : ℝ) (kp : 0<K) :
    ∀ᶠ X : ℝ in atTop, K*(primorial ⌊(Real.log X)^d⌋₊:ℝ)^p*(Real.log X)^B ≤
      Real.exp ((Real.log X)^ε) := by
  have eventually := (log_primorial_majorant dp de ((p:ℝ)*Real.log 4) B (Real.log K))
  filter_upwards [Real.tendsto_log_atTop.eventually eventually,eventually_gt_atTop (1:ℝ)] with X h hx
  let y := Real.log X
  let z := y^d
  let q := primorial ⌊z⌋₊
  have yp : 0<y := Real.log_pos hx
  have zp : 0<z := Real.rpow_pos_of_pos yp d
  have qp : 0<(q:ℝ) := by exact_mod_cast primorial_pos ⌊z⌋₊
  have qt : (q:ℝ) ≤ (4:ℝ)^⌊z⌋₊ := by exact_mod_cast primorial_le_four_pow ⌊z⌋₊
  have lu := Real.log_le_log qp qt
  rw [Real.log_pow] at lu
  have lq : Real.log q ≤ z*Real.log 4 := lu.trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le zp.le) (Real.log_nonneg (by norm_num)))
  change K*(q:ℝ)^p*y^B ≤ Real.exp (y^ε)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul kp.ne' (by positivity),
    Real.log_pow,Real.log_rpow yp]
  change (p:ℝ)*Real.log 4*z + B*Real.log y+Real.log K ≤ y^ε at h
  linarith [mul_le_mul_of_nonneg_left lq (Nat.cast_nonneg (α:=ℝ) p)]

/-- Power saving against X for the same factors. This absorbs the conductor
costs in character sums before extracting a positive fraction of the main term. -/
theorem hexagon_primorial_dyadic_power_scale {d η : ℝ} (dp : 0<d) (d1 : d<1) (ep : 0<η)
    (p : ℕ) (B K : ℝ) (kp : 0<K) :
    ∀ᶠ X : ℝ in atTop, K*(primorial ⌊(Real.log X)^d⌋₊:ℝ)^p*(Real.log X)^B ≤ X^η := by
  let e := (d+1)/2
  have de : d<e := by dsimp [e]; linarith
  have e1 : e<1 := by dsimp [e]; linarith
  have small := (power_ratio_zero e1).eventually (gt_mem_nhds ep)
  filter_upwards [hexagon_primorial_dyadic_density_scale dp de p B K kp,
    Real.tendsto_log_atTop.eventually small,eventually_gt_atTop (1:ℝ)] with X bound h hx
  have xp : 0<X := by linarith
  have yp := Real.log_pos hx
  change (Real.log X)^e/(Real.log X)^(1:ℝ)<η at h
  rw [Real.rpow_one] at h
  apply bound.trans
  rw [Real.rpow_def_of_pos xp,Real.exp_le_exp]
  exact ((div_lt_iff₀ yp).mp h).le.trans_eq (mul_comm ..)

/-- Choose the Buchstab drop far enough to meet the prime, operator and
moving-interval power margins simultaneously. -/
theorem hexagon_dyadic_parameter {d : ℝ} (dp : 0<d) (D : ℝ) :
    ∃ u : ℝ, 63<u ∧ D+2<d*(u/2-1) ∧ buchstab (u+1)<buchstab u := by
  obtain ⟨u,hu,drop⟩ := exists_buchstab_gt_shift (max 63 (2*((D+2)/d+1)))
  have hi := (le_max_right 63 _).trans_lt hu
  have lim : (D+2)/d<u/2-1 := by linarith
  exact ⟨u,(le_max_left ..).trans_lt hu,by simpa only [mul_comm d] using (div_lt_iff₀ dp).mp lim,drop⟩

end BandCollapse
