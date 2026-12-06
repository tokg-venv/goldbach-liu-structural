import HexagonDyadicCounting
import HexagonDyadicScale

/-! # Uniform arithmetic error on a dyadic progression -/
set_option autoImplicit false
noncomputable section
open Finset Set Filter ConditionalGoldbach GoldbachSpectral435
namespace BandCollapse

/-- Absolute von Mangoldt mass of a unit-bounded grid test. -/
private theorem unit_grid_mass {U : ℕ} (_up : 1≤U) {B : ℝ→ℝ}
    (cap : ∀ x, 0≤B x ∧ B x≤1) :
    ∑ m∈Finset.Icc 1 U, |mangoldt m*B m| ≤ (U:ℝ)*Real.log U := by
  have term (m : ℕ) (hm : m∈Finset.Icc 1 U) : |mangoldt m*B m|≤Real.log U := by
    have n := Finset.mem_Icc.mp hm
    have pos : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have lp := ArithmeticFunction.vonMangoldt_nonneg (n:=m)
    rw [abs_of_nonneg (mul_nonneg lp (cap m).1)]
    exact (mul_le_of_le_one_right lp (cap m).2).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log pos (by exact_mod_cast n.2)))
  simpa using Finset.sum_le_card_nsmul _ _ _ term

/-- A pointwise upper bound on the signed bias, valid also when the signed
sum happens to be negative. -/
theorem hexagon_bias_uniform_cap {N U : ℕ} (up : 1≤U) (nu : U<N) (B : ℝ→ℝ)
    (cap : ∀ x, 0≤B x ∧ B x≤1) (supp : ∀ n : ℕ, U<n → B n=0) :
    hexagonBias N B≤(U:ℝ)*Real.log U*Real.log N := by
  classical
  let S := (Finset.Icc 1 U).filter (fun m => m.Coprime N)
  let F := fun m : ℕ => ArithmeticFunction.vonMangoldt m*B m*
    (ArithmeticFunction.vonMangoldt (N-m)-ArithmeticFunction.vonMangoldt (N+m))
  have eq : hexagonBias N B=∑ m∈S,F m := by
    unfold hexagonBias
    symm
    apply sum_subset (filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
    intro m hm no
    have lo := (Finset.mem_Icc.mp (mem_filter.mp hm).1).1
    have extra : U < m := by by_contra! le; exact no (mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,le⟩,(mem_filter.mp hm).2⟩)
    simp [F,supp m extra]
  rw [eq]
  have term (m : ℕ) (hm : m∈S) : F m≤Real.log U*Real.log N := by
    have range := Finset.mem_Icc.mp (mem_filter.mp hm).1
    have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have nm : 0<((N-m:ℕ):ℝ) := by exact_mod_cast (show 0<N-m by omega)
    have p : 0≤ArithmeticFunction.vonMangoldt m*B m := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (cap m).1
    have p1 : ArithmeticFunction.vonMangoldt m*B m≤Real.log U :=
      (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (cap m).2).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log mp (by exact_mod_cast range.2)))
    have p2 : ArithmeticFunction.vonMangoldt (N-m)≤Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log nm (by exact_mod_cast Nat.sub_le N m))
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ ArithmeticFunction.vonMangoldt_nonneg) p).trans
      (mul_le_mul p1 p2 ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast up)))
  have card : S.card≤U := (Finset.card_filter_le ..).trans (by simp)
  calc
    _ ≤ (S.card:ℝ)*(Real.log U*Real.log N) := by simpa using Finset.sum_le_card_nsmul _ _ _ term
    _ ≤ U*(Real.log U*Real.log N) := mul_le_mul_of_nonneg_right (by exact_mod_cast card)
      (mul_nonneg (Real.log_nonneg (by exact_mod_cast up)) (Real.log_nonneg (by exact_mod_cast up.trans nu.le)))
    _ = _ := by ring

/-- Simplified uniform progression estimate at q,U,log(6X)≤X^(1/32).
The right-hand side pays all conductor and shift costs with a power saving. -/
theorem hexagon_small_progression_error :
    ∃ A : ℝ, 0<A ∧ ∀ X q U : ℕ, [NeZero q] → 1≤X → 4≤q → 4*q≤3*X → 4*U≤3*X →
      1≤U → (q:ℝ)≤(X:ℝ)^(1/32:ℝ) → (U:ℝ)≤(X:ℝ)^(1/32:ℝ) → Real.log (6*X)≤(X:ℝ)^(1/32:ℝ) →
      ∀ a : ZMod q, ∀ B : ℝ→ℝ, (∀ x, 0≤B x ∧ B x≤1) → (∀ n : ℕ, U<n → B n=0) →
      |hexagonProgressionSum q (3*X) a B -
        (principalMass q (3*X) broad/q.totient)*hexagonUnitBias q U a B| ≤ A*(X:ℝ)^(7/8:ℝ) := by
  obtain ⟨C,D,cp,dp,est⟩ := hexagon_progression_average
  let A := 2*(6*C+4+D)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro X q U inst hx hq hq3 hu3 up qsmall usmall lg a B cap supp
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  let R := (X:ℝ)^(1/32:ℝ)
  have r1 : 1≤R := Real.one_le_rpow x1 (by norm_num)
  have rp : 0<R := by linarith
  have pow (n : ℕ) : R^n=(X:ℝ)^((1/32:ℝ)*n) := by
    dsimp only [R]; rw [Real.rpow_mul xp.le,Real.rpow_natCast]
  have sqrt : Real.sqrt (3*X)≤2*R^16 := by
    rw [Real.sqrt_eq_rpow,pow,show (1/32:ℝ)*(16:ℕ)=1/2 by norm_num,Real.mul_rpow (by norm_num) xp.le]
    have t : (3:ℝ)^(1/2:ℝ)≤2 := by rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]; norm_num
    gcongr
  have quarter : (3*(X:ℝ))^(1/4:ℝ)≤3*R^8 := by
    rw [pow,show (1/32:ℝ)*(8:ℕ)=1/4 by norm_num,Real.mul_rpow (by norm_num) xp.le]
    have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (by norm_num : (1/4:ℝ)≤1)
    rw [Real.rpow_one] at le; gcongr
  have lu : Real.log U≤R := (Real.log_le_log (by exact_mod_cast (show 0<U by omega))
    (show (U:ℝ)≤6*X by exact_mod_cast (show U≤6*X by omega))).trans lg
  have lx : Real.log (3*X)≤R := (Real.log_le_log (by positivity) (by linarith : 3*(X:ℝ)≤6*X)).trans lg
  have m := (unit_grid_mass up cap).trans (mul_le_mul usmall lu (Real.log_nonneg (by exact_mod_cast up)) rp.le)
  have h := est q hq (3*X) U (by omega) hq3 hu3 a B supp
  push_cast at h
  rw [show (2:ℝ)*(3*X)=6*X by ring] at h
  have lg3 := Real.log_nonneg (by linarith : 1≤3*(X:ℝ))
  have lg6 := Real.log_nonneg (by linarith : 1≤6*(X:ℝ))
  have p1 : Real.sqrt (3*X)*(C*(3*X:ℝ)^(1/4:ℝ)*(q:ℝ)^2) ≤ 6*C*R^26 := by
    calc
      _ ≤ (2*R^16)*(C*(3*R^8)*R^2) := by gcongr
      _ = _ := by ring
  have p2 : 2*Real.sqrt (3*X)*Real.log (3*X) ≤ 4*R^26 := by
    calc
      _ ≤ 2*(2*R^16)*R := by gcongr
      _ = 4*R^17 := by ring
      _ ≤ _ := by exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide)) (by norm_num)
  have p3 : D*U*Real.log (6*X) ≤ D*R^26 := by
    calc
      _ ≤ D*R*R := by gcongr
      _ = D*R^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide)) dp.le
  refine h.trans ?_
  calc
    _ ≤ (2*(6*C*R^26+4*R^26+D*R^26))*(R*R) := by gcongr
    _ = A*R^28 := by dsimp [A]; ring
    _ = _ := by rw [pow]; norm_num

/-- A common numerical threshold for many moduli in the chosen even
residue class. The inputs compare the explicit character error with the
positive row, so the estimate applies to every sufficiently large dyad. -/
theorem hexagon_count_from_positive_average :
    ∃ A : ℝ, 0<A ∧ ∃ X₀ : ℕ, ∀ X q U a : ℕ, ∀ [NeZero q], X₀≤X →
      4≤q → q≤X → 4*U≤3*X → 1<U → U<X →
      (q:ℝ)≤(X:ℝ)^(1/32:ℝ) → (U:ℝ)≤(X:ℝ)^(1/32:ℝ) → Real.log (6*X)≤(X:ℝ)^(1/32:ℝ) →
      ∀ B : ℝ→ℝ, (∀ x, 0≤B x ∧ B x≤1) → (∀ n : ℕ, U<n → B n=0) →
      ∀ L : ℝ, 0<L → L≤hexagonUnitBias q U a B →
      A*(X:ℝ)^(7/8:ℝ) ≤ (X:ℝ)*L/(16*q) → 4*q≤3*X →
      (X:ℝ)*L/(16*q*((U:ℝ)*Real.log U*Real.log (2*X))) -
        (hexagonPowerExceptions X U).card ≤
        ((((hexagonDyadicClass X q a).filter (fun N => L/48<hexagonBias N B)) \ hexagonPowerExceptions X U).card:ℝ) := by
  obtain ⟨A,ap,error⟩ := hexagon_small_progression_error
  obtain ⟨k,principal⟩ := principal_lower
  refine ⟨A,ap,max 1 k,?_⟩
  intro X q U a inst xx q4 qx ux1 u1 ux qsmall usmall logs B cap supp L lp row budget q3
  have xpN := (le_max_left 1 k).trans xx
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have fp : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have uq : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have bmass := principal (3*X) (by have := (le_max_right 1 k).trans xx; omega) q (by omega) q3
  push_cast at bmass
  have phi : (q.totient:ℝ)≤q := by exact_mod_cast q.totient_le
  have coef : 3*(X:ℝ)/(16*q) ≤ principalMass q (3*X) broad/q.totient := by
    calc
      _ = (3*X/16)/(q:ℝ) := by ring
      _ ≤ (3*X/16)/(q.totient:ℝ) := div_le_div_of_nonneg_left (by positivity) fp phi
      _ ≤ _ := div_le_div_of_nonneg_right bmass fp.le
  have err := error X q U xpN q4 q3 ux1 u1.le qsmall usmall logs a B cap supp
  let P := hexagonProgressionSum q (3*X) a B
  have lower : (X:ℝ)*L/(8*q) ≤ P := by
    have main := mul_le_mul coef row lp.le ((by positivity : 0 ≤ 3*(X:ℝ)/(16*q)).trans coef)
    have off := (abs_le.mp err).1
    change - (A*(X:ℝ)^(7/8:ℝ)) ≤ P - _ at off
    have eq : 3*(X:ℝ)/(16*q)*L-(X:ℝ)*L/(16*q)=(X:ℝ)*L/(8*q) := by ring
    linarith only [main,off,budget,eq]
  let V := (U:ℝ)*Real.log U*Real.log (2*X)
  have vp : 0<V := by
    dsimp only [V]
    exact mul_pos (mul_pos uq (Real.log_pos (by exact_mod_cast u1 : (1:ℝ)<(U:ℝ))))
      (Real.log_pos (by exact_mod_cast (show 1<2*X by omega)))
  have bounds (N : ℕ) (hn : N∈hexagonDyadicClass X q a) : hexagonBias N B≤V := by
    have n := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have h := hexagon_bias_uniform_cap u1.le (ux.trans_le n.1) B cap supp
    refine h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0<N by omega))
      (by exact_mod_cast n.2)) (mul_nonneg uq.le (Real.log_nonneg (by exact_mod_cast u1.le))))
  have count := hexagon_dyadic_many (U:=U) (by omega : 0<X) B (by positivity : 0≤L/48) vp bounds
  have quotient : (((2*X)/q+1:ℕ):ℝ)≤3*X/q := by
    have z : (((2*X)/q:ℕ):ℝ)≤2*(X:ℝ)/q := by
      apply (le_div_iff₀ qp).mpr
      exact_mod_cast Nat.div_mul_le_self (2*X) q
    have one : (1:ℝ)≤X/(q:ℝ) := (one_le_div qp).mpr (by exact_mod_cast qx)
    push_cast
    exact (add_le_add z one).trans_eq (by ring)
  apply le_trans _ count
  apply sub_le_sub_right
  have sub : (X:ℝ)*L/(16*q) ≤ P-(((2*X)/q+1:ℕ):ℝ)*(L/48) := by
    have h := mul_le_mul_of_nonneg_right quotient (by positivity : 0≤L/48)
    have eq : (X:ℝ)*L/(8*q)-3*X/q*(L/48)=(X:ℝ)*L/(16*q) := by ring
    linarith
  change (X:ℝ)*L/(16*q*V) ≤ (P-_)/V
  rw [← div_div]
  exact div_le_div_of_nonneg_right sub vp.le

end BandCollapse
