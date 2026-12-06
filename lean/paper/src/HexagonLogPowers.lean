import HexagonDyadicScale
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Logarithmic scales for the prime-count and original norm bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter
namespace BandCollapse

/-- An arbitrarily small gain in exponent absorbs any fixed constant. -/
theorem hexagon_eventually_power_gap {a b : ℝ} (ab : a<b) (K : ℝ) :
    ∀ᶠ y : ℝ in atTop, K*y^a<y^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr ab)).eventually_gt_atTop K,
    eventually_gt_atTop (0:ℝ)] with y h yp
  rw [Real.rpow_sub yp] at h
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos yp a)).mp h

set_option maxHeartbeats 1100000 in
/-- Numerator and denominator margins of an individual Hexagon modulus.
The square-root majorant includes all small proper prime powers. -/
theorem hexagon_logarithmic_point_margins {d u D c A : ℝ} (dp : 0<d) (d1 : d<1)
    (up : 63<u) (Dp : 0<D) (cp : 0<c) (ap : 0<A) (gap : D+10<d*(u/2-1)) :
    ∀ᶠ y : ℝ in atTop,
    let M := (y^d)^(u+1)
    let H := (y^d)^u
    let U := ⌊2*M⌋₊
    let L := c*H/Real.log (y^d)
    1≤L ∧ (2*y)^D+((U.sqrt*Nat.log 2 U:ℕ):ℝ) <
      (L/48)/(Real.log U*(2*y)) ∧
      A*M^2*(2*y)^(2*D)<H*(L/48)^2 := by
  let m := d*(u+1)
  let h := d*u
  have mp : 0 < m := mul_pos dp (by linarith)
  have hp : 0<h := mul_pos dp (by linarith)
  have mhalf : m/2+4<h := by dsimp [m,h]; linarith [gap]
  have hD : D+4<h := by dsimp [h]; nlinarith [mul_pos dp (show 0<u by linarith)]
  have op : 2*m+2*D < 3*h-2 := by dsimp [m,h]; linarith [gap]
  have f1 := hexagon_eventually_power_gap (a:=1) (b:=h) (by linarith) (1/c)
  have f2 := hexagon_eventually_power_gap (a:=D+2) (b:=h-1) (by linarith) (192*(2:ℝ)^D/c)
  let J := 2/Real.log 2
  have jp : 0<J := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have f3 := hexagon_eventually_power_gap (a:=m/2+3) (b:=h-1) (by linarith) (192*J/c)
  have f4 := hexagon_eventually_power_gap op (A*(2:ℝ)^(2*D)*(48/c)^2)
  have flog := (isLittleO_log_rpow_atTop (r:=1) one_pos).bound (by positivity : 0<1/(1+m))
  filter_upwards [f1,f2,f3,f4,flog,eventually_gt_atTop (2:ℝ)] with y r1 r2 r3 r4 logSmall hy
  intro M H U L
  have yp : 0<y := by linarith
  have logy := Real.log_pos (show 1<y by linarith)
  have zp := Real.rpow_pos_of_pos yp d
  have yz : 1<y^d := Real.one_lt_rpow (by linarith) dp
  have lz := Real.log_pos yz
  have Mdef : M=y^m := (Real.rpow_mul yp.le d (u+1)).symm
  have Hdef : H=y^h := (Real.rpow_mul yp.le d u).symm
  have M1 : 1≤M := Mdef ▸ Real.one_le_rpow (by linarith) mp.le
  have Mpos := zero_lt_one.trans_le M1
  have u2 : 2≤U := (Nat.le_floor_iff (by positivity : 0≤2*M)).mpr (by push_cast; linarith)
  have Ub : (U:ℝ)≤2*M := Nat.floor_le (by positivity)
  have Ur : 1<(U:ℝ) := by exact_mod_cast (show 1<U by omega)
  have ulog := Real.log_pos Ur
  have logu : Real.log U ≤ y := by
    have ub := Real.log_le_log (by linarith) Ub
    rw [Real.log_mul (by norm_num) Mpos.ne',Mdef,Real.log_rpow yp] at ub
    simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos logy,abs_of_pos yp] at logSmall
    have δ := (le_div_iff₀ (by positivity : 0<1+m)).mp
      (show Real.log y ≤ y/(1+m) from logSmall.trans_eq (by ring))
    have := Real.log_le_log (by norm_num : (0:ℝ)<2) hy.le
    linarith
  have logz : Real.log (y^d) ≤ y := by
    rw [Real.log_rpow yp]
    exact (mul_le_of_le_one_left logy.le d1.le).trans (Real.log_le_self yp.le)
  have Lb : c*y^(h-1)≤L := by
    rw [Real.rpow_sub yp,Real.rpow_one]
    change _≤c*H/Real.log (y^d)
    rw [Hdef,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) lz logz
  have L1 : 1≤L := by
    rw [Real.rpow_one] at r1
    have a := (div_lt_iff₀ cp).mp (show y/c<y^h from (by convert r1 using 1; ring))
    have p : 1<c*y^(h-1) := by rw [Real.rpow_sub yp,Real.rpow_one,← mul_div_assoc]; apply (lt_div_iff₀ yp).mpr; linarith
    exact p.le.trans Lb
  have su : (U.sqrt:ℝ) ≤ 2*y^(m/2) := by
    have sq : (U.sqrt:ℝ)^2≤(U:ℝ) := by exact_mod_cast Nat.sqrt_le' U
    have p : (y^(m/2))^2=y^m := by
      rw [← Real.rpow_natCast,← Real.rpow_mul yp.le]; congr 1; norm_num
    rw [Mdef] at Ub
    apply (sq_le_sq₀ (Nat.cast_nonneg (α:=ℝ) U.sqrt) (by positivity : 0≤2*y^(m/2))).mp
    rw [mul_pow,p]
    linarith only [sq,Ub,show 0≤y^m by positivity]
  have nu : (Nat.log 2 U:ℝ) ≤ y/Real.log 2 := by
    have h := Real.natLog_le_logb U 2
    exact h.trans (div_le_div_of_nonneg_right logu (Real.log_nonneg (by norm_num)))
  have cost : ((U.sqrt*Nat.log 2 U:ℕ):ℝ) ≤ J*y^(m/2+1) := by
    push_cast
    have lb := Real.log_pos (by norm_num : (1:ℝ)<2)
    calc
      _ ≤ (2*y^(m/2))*(y/Real.log 2) := mul_le_mul su nu (Nat.cast_nonneg _) (by positivity)
      _ = J*y^(m/2+1) := by rw [Real.rpow_add_one yp.ne']; dsimp [J]; ring
  have double : (2*y)^D=(2:ℝ)^D*y^D := Real.mul_rpow (by norm_num) yp.le
  have a1 : (2*y)^D * (2*y^2)<c*y^(h-1)/96 := by
    rw [double]
    rw [Real.rpow_add yp,Real.rpow_two] at r2
    apply (lt_div_iff₀ (by norm_num)).mpr
    have t := (div_lt_iff₀ cp).mp (show 192*(2:ℝ)^D*(y^D*y^2)/c<y^(h-1) by convert r2 using 1; ring)
    linarith
  have a2 : J*y^(m/2+1)*(2*y^2)<c*y^(h-1)/96 := by
    have e : y^(m/2+3)=y^(m/2+1)*y^2 := by rw [show m/2+3=(m/2+1)+2 by ring,Real.rpow_add yp,Real.rpow_two]
    rw [e] at r3
    have t := (div_lt_iff₀ cp).mp (show 192*J*(y^(m/2+1)*y^2)/c<y^(h-1) by convert r3 using 1; ring)
    apply (lt_div_iff₀ (by norm_num)).mpr; linarith
  have prime : (2*y)^D + ((U.sqrt*Nat.log 2 U:ℕ):ℝ) < (L/48)/(Real.log U*(2*y)) := by
    apply (lt_div_iff₀ (mul_pos ulog (by positivity))).mpr
    have nn : 0≤(2*y)^D+((U.sqrt*Nat.log 2 U:ℕ):ℝ) := by positivity
    calc
      _ ≤ ((2*y)^D+((U.sqrt*Nat.log 2 U:ℕ):ℝ))*(2*y^2) :=
        mul_le_mul_of_nonneg_left (by have le := mul_le_mul_of_nonneg_right logu (by positivity : 0≤2*y); exact le.trans_eq (by ring)) nn
      _ ≤ ((2*y)^D+J*y^(m/2+1))*(2*y^2) := mul_le_mul_of_nonneg_right (add_le_add (le_refl _) cost) (by positivity)
      _ < L/48 := by linarith
  refine ⟨L1,prime,?_⟩
  have lh : (L/48)^2 ≥ (c*y^(h-1)/48)^2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
  have pow2 : M^2*(2*y)^(2*D)=(2:ℝ)^(2*D)*y^(2*m+2*D) := by
    rw [Mdef,Real.mul_rpow (by norm_num) yp.le,Real.rpow_add yp,← Real.rpow_natCast (y^m) 2,← Real.rpow_mul yp.le]
    norm_num; rw [mul_comm m 2]; ring
  have pow3 : H*(c*y^(h-1)/48)^2=(c/48)^2*y^(3*h-2) := by
    rw [Hdef,show 3*h-2=h+(h-1)*2 by ring,Real.rpow_add yp,Real.rpow_mul yp.le (h-1) 2,Real.rpow_two]
    ring
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left lh (by rw [Hdef]; positivity))
  rw [pow3,mul_assoc A,pow2]
  have eq : (48/c)^2*(c/48)^2=1 := by field_simp
  have h' := mul_lt_mul_of_pos_right r4 (by positivity : 0<(c/48)^2)
  calc
    _ = (A*2^(2*D)*(48/c)^2*y^(2*m+2*D))*(c/48)^2 := by field_simp
    _ < _ := h'.trans_eq (mul_comm ..)
end BandCollapse
