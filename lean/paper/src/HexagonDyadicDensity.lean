import HexagonProgressionError
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The density loss after removing all prime power exceptions -/
set_option autoImplicit false
noncomputable section
open Filter
namespace BandCollapse

/-- Compare the actual exceptional set with the demanded subexponential
density, uniformly for small U. -/
private theorem hexagon_exceptions_below_density {ε : ℝ} (ep : 0<ε) (e1 : ε<1) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, (U:ℝ)≤(X:ℝ)^(1/32:ℝ) →
      ((hexagonPowerExceptions X U).card:ℝ) ≤ (X:ℝ)/Real.exp ((Real.log X)^ε) := by
  let R := fun X : ℕ => (X:ℝ)^(1/32:ℝ)
  have one := tendsto_natCast_atTop_atTop (R:=ℝ)
  have r := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp one
  have lg := Real.tendsto_log_atTop.comp one
  have small := (tendsto_rpow_neg_atTop (by linarith : 0<1-ε)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ulog := (hexagon_primorial_dyadic_power_scale (d:=1/2) (η:=1/32)
    (by norm_num) (by norm_num) (by norm_num) 0 1 3 (by norm_num)).filter_mono le_rfl
  filter_upwards [one.eventually ulog,lg.eventually small,lg.eventually_gt_atTop 2,
    r.eventually_gt_atTop (2/Real.log 2),eventually_ge_atTop (2:ℕ)] with X logs yes ly xk x2
  intro U ub
  have x1 : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have xp := zero_lt_one.trans_le x1
  let y := Real.log (X:ℝ)
  have yp : 0<y := by change 2<y at ly; linarith
  have rr : 1≤R X := Real.one_le_rpow x1 (by norm_num)
  have rp := zero_lt_one.trans_le rr
  have exp : Real.exp (y^ε) ≤ (X:ℝ)^(1/8:ℝ) := by
    change y^(-(1-ε))<1/8 at yes
    rw [neg_sub,Real.rpow_sub yp,Real.rpow_one] at yes
    rw [Real.rpow_def_of_pos xp,Real.exp_le_exp]
    exact ((div_lt_iff₀ yp).mp yes).le.trans_eq (mul_comm ..)
  have logs' : Real.log (2*(X:ℝ))≤R X := by
    simp only [pow_zero,mul_one,Real.rpow_one] at logs
    rw [Real.log_mul (by norm_num) xp.ne']
    change 2<Real.log (X:ℝ) at ly
    linarith only [logs,Real.log_two_lt_d9,ly]
  have cost := hexagon_card_power_exceptions X U
  have fac : ((hexagonPowerExceptions X U).card:ℝ) ≤ ((2*X).sqrt:ℝ)*(Nat.log 2 (2*X):ℝ)*U := by exact_mod_cast cost
  have sq : ((2*X).sqrt:ℝ) ≤ 2*Real.sqrt X := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt xp.le]
    have h : ((2*X).sqrt:ℝ)^2≤((2*X:ℕ):ℝ) := by exact_mod_cast Nat.sqrt_le' (2*X)
    push_cast at h; linarith only [h,xp]
  have nlog : (Nat.log 2 (2*X):ℝ) ≤ R X/Real.log 2 := by
    have h := Real.natLog_le_logb (2*X) 2
    simp only [Real.logb,Nat.cast_mul,Nat.cast_ofNat] at h
    exact h.trans (div_le_div_of_nonneg_right logs' l2.le)
  change 2/Real.log 2<R X at xk
  have bound : ((hexagonPowerExceptions X U).card:ℝ) ≤ Real.sqrt X*(R X)^3 := by
    refine fac.trans ?_
    calc
      _ ≤ (2*Real.sqrt X)*(R X/Real.log 2)*(R X) := by gcongr
      _ = Real.sqrt X*(R X)^2*(2/Real.log 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left xk.le (by positivity)).trans_eq (by ring)
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ (Real.sqrt X*(R X)^3)*(X:ℝ)^(1/8:ℝ) :=
      mul_le_mul bound exp (Real.exp_pos _).le (by positivity)
    _ = (X:ℝ)^(23/32:ℝ) := by
      dsimp only [R]; rw [Real.sqrt_eq_rpow,← Real.rpow_natCast ((X:ℝ)^(1/32:ℝ)) 3,← Real.rpow_mul xp.le,
        ← Real.rpow_add xp,← Real.rpow_add xp]; norm_num
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (23/32:ℝ)≤1)

/-- For each sufficiently large dyadic base the arithmetic error and the
single-class loss fit within the requested lower bound on the cardinality. -/
theorem hexagon_dyadic_arithmetic_margins {d ε m : ℝ} (dp : 0<d) (de : d<ε) (e1 : ε<1) (mp : 0 < m)
    (A : ℝ) (ap : 0<A) :
    ∀ᶠ X : ℕ in atTop,
    let y := Real.log (X:ℝ)
    let q := primorial ⌊y^d⌋₊
    let U := ⌊2*y^m⌋₊
    4≤q ∧ 4*q≤3*X ∧ 4*U≤3*X ∧ 1<U ∧ U<X ∧
    (q:ℝ)≤(X:ℝ)^(1/32:ℝ) ∧ (U:ℝ)≤(X:ℝ)^(1/32:ℝ) ∧ Real.log (6*X)≤(X:ℝ)^(1/32:ℝ) ∧
    ∀ L : ℝ, 1≤L →
    A*(X:ℝ)^(7/8:ℝ) ≤ (X:ℝ)*L/(16*q) ∧
    (X:ℝ)/Real.exp (y^ε) ≤ (X:ℝ)*L/(16*q*((U:ℝ)*Real.log U*Real.log (2*X))) -
      ((hexagonPowerExceptions X U).card:ℝ) := by
  have d1 := de.trans e1
  let xcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have loggrow := Real.tendsto_log_atTop.comp xcast
  have z := (tendsto_rpow_atTop dp).comp loggrow
  have mg := (tendsto_rpow_atTop mp).comp loggrow
  have rg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp xcast
  have qbound := hexagon_primorial_dyadic_power_scale dp d1 (by norm_num : (0:ℝ)<1/32) 1 0 1 (by norm_num)
  have ubound := hexagon_primorial_dyadic_power_scale dp d1 (by norm_num : (0:ℝ)<1/32) 0 m 2 (by norm_num)
  have logs := hexagon_primorial_dyadic_power_scale dp d1 (by norm_num : (0:ℝ)<1/32) 0 1 4 (by norm_num)
  have cost := hexagon_primorial_dyadic_density_scale dp de 1 (m+2) 128 (by norm_num)
  have lu := (isLittleO_log_rpow_atTop (r:=1) one_pos).bound (by positivity : 0<1/(1 + m))
  filter_upwards [xcast.eventually qbound,xcast.eventually ubound,xcast.eventually logs,xcast.eventually cost,
    z.eventually_ge_atTop 3,mg.eventually_ge_atTop 2,loggrow.eventually_gt_atTop 3,
    loggrow.eventually lu,rg.eventually_gt_atTop (max 4 (16*A)),eventually_ge_atTop (2:ℕ),
    hexagon_exceptions_below_density (dp.trans de) e1] with X qb ub lb cb z3 m2 ly lsmall large x2 exc
  intro y q U
  let R := (X:ℝ)^(1/32:ℝ)
  have yp : 0<y := by change 3<y at ly; linarith
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have zp := Real.rpow_pos_of_pos yp d
  have xp1 : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have q4 : 4≤q := by
    have f : 3≤⌊y^d⌋₊ := (Nat.le_floor_iff zp.le).mpr (by push_cast; exact z3)
    have dv := primorial_dvd_primorial f
    have le := Nat.le_of_dvd (primorial_pos _) dv
    have six : primorial 3=6 := by decide
    rw [six] at le; exact le_trans (by decide : 4≤6) le
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have u2 : 2≤U := (Nat.le_floor_iff (by positivity : 0≤2*y^m)).mpr (by change 2≤y^m at m2; push_cast; linarith)
  have uu : (U:ℝ)≤2*y^m := Nat.floor_le (by positivity)
  have qR : (q:ℝ)≤R := by simpa [q,R,y] using qb
  have uR : (U:ℝ)≤R := uu.trans (by simpa [R,y] using ub)
  have r4 : 4<R := (le_max_left ..).trans_lt large
  have rA : 16*A<R := (le_max_right ..).trans_lt large
  have rpos : 0<R := by linarith
  have rpow (n : ℕ) : R^n=(X:ℝ)^((1/32:ℝ)*n) := by dsimp only [R]; rw [Real.rpow_mul xp.le,Real.rpow_natCast]
  have xeq : (X:ℝ)=R^32 := by rw [rpow]; norm_num
  have small : 4*R<(X:ℝ) := by
    have sr : R^2≤R^32 := pow_le_pow_right₀ (by linarith) (by decide)
    rw [xeq]; nlinarith [mul_lt_mul_of_pos_right r4 rpos]
  have qX : 4*q≤3*X := by exact_mod_cast (show 4*(q:ℝ)≤3*X by linarith only [qR,small,xp])
  have uX : 4*U≤3*X := by exact_mod_cast (show 4*(U:ℝ)≤3*X by linarith only [uR,small,xp])
  have ux : U<X := by exact_mod_cast (show (U:ℝ)<X by linarith only [uR,small,rpos])
  have l6 : Real.log (6*X)≤R := by
    rw [Real.log_mul (by norm_num) xp.ne']
    have l : 4*y≤R := by simpa [y,R] using lb
    have log6 := Real.log_le_self (by norm_num : (0:ℝ)≤6)
    change 3<y at ly
    change Real.log 6+y≤R
    linarith only [ly,l,log6]
  refine ⟨q4,qX,uX,by omega,ux,qR,uR,l6,?_⟩
  intro L L1
  have op : A*(X:ℝ)^(7/8:ℝ) ≤ X*L/(16*q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have pow28 : (X:ℝ)^(7/8:ℝ)=R^28 := by rw [rpow]; norm_num
    rw [pow28]
    calc
      _ = (16*A)*R^28*q := by ring
      _ ≤ R*R^28*R := by gcongr
      _ = R^30 := by ring
      _ ≤ R^32 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := by rw [← xeq]; exact le_mul_of_one_le_right xp.le L1
  refine ⟨op,?_⟩
  have u1 : (1:ℝ)<U := by exact_mod_cast (show 1<U by omega)
  have lx := Real.log_pos (show (1:ℝ)<2*X by linarith [xp1])
  have lp := Real.log_pos u1
  have ly' : 3<y := ly
  have logu : Real.log U≤y := by
    have h := Real.log_le_log (by linarith) uu
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos yp _).ne',Real.log_rpow yp] at h
    change ‖Real.log y‖ ≤ 1/(1 + m)*‖y^((1:ℝ))‖ at lsmall
    simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos (Real.log_pos (by linarith : 1<y)),abs_of_pos yp] at lsmall
    change Real.log y≤1/(1 + m)*y at lsmall
    have s := (le_div_iff₀ (by positivity : 0<1 + m)).mp (show Real.log y≤y/(1 + m) by convert lsmall using 1; ring)
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤y by linarith)]
  have log2 : Real.log (2*X)≤2*y := by
    rw [Real.log_mul (by norm_num) xp.ne']; change Real.log 2+y≤2*y; linarith [Real.log_two_lt_d9]
  let V := 16*(q:ℝ)*((U:ℝ)*Real.log U*Real.log (2*X))
  have vp : 0<V := by dsimp only [V]; positivity
  have double : 2*V≤Real.exp (y^ε) := by
    apply le_trans _ (show 128*(q:ℝ)*y^(m+2)≤Real.exp (y^ε) by simpa [q,y] using cb)
    dsimp only [V]
    calc
      _ ≤ 2*(16*(q:ℝ)*((2*y^m)*y*(2*y))) := by gcongr
      _ = 128*q*y^(m+2) := by rw [Real.rpow_add yp,Real.rpow_two]; ring
  have frac : 2*((X:ℝ)/Real.exp (y^ε)) ≤ (X:ℝ)*L/V := by
    apply (le_div_iff₀ vp).mpr
    have b := (div_le_one (Real.exp_pos _)).mpr double
    calc
      _ = (X:ℝ)*(2*V/Real.exp (y^ε)) := by ring
      _ ≤ X*1 := mul_le_mul_of_nonneg_left b xp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left L1 xp.le
  change _ ≤ (X:ℝ)*L/V-_
  linarith only [frac,exc U uR]
end BandCollapse
