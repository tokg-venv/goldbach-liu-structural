import HexagonPrimePowerSaving
import PrimeMass
import Mathlib.NumberTheory.AbelSummation

/-! # Uniform short-interval sums against translated smooth tests -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Chebyshev
namespace BandCollapse

/-- Quantitative summation by parts on a moving interval with zero endpoint
weights. The integral of the smooth test is the continuous main term. -/
private theorem hexagon_abel_interval {a b D V : ℝ} (ha : 0≤a) (hab : a≤b)
    (f : ℝ→ℝ) (hd : ContDiff ℝ 1 f) (fa : f a=0) (fb : f b=0)
    (hD : ∀ t∈Icc a b, |deriv f t| ≤ D)
    (hV : ∀ t∈Icc a b, |Chebyshev.psi t-t| ≤ V) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * ArithmeticFunction.vonMangoldt n) -
      ∫ t in a..b, f t| ≤ D*V*(b-a) := by
  have dc := hd.continuous_deriv (by decide)
  have df := hd.differentiable one_ne_zero
  have parts := sum_mul_eq_sub_sub_integral_mul (fun n => ArithmeticFunction.vonMangoldt n)
    ha hab (fun t _ => df t) (dc.integrableOn_Icc (a:=a) (b:=b))
  simp only [← Chebyshev.psi_eq_sum_Icc,fa,fb,zero_mul,sub_self,zero_sub,
    ← intervalIntegral.integral_of_le hab] at parts
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=f) (v:=fun x : ℝ => x) (fun t _ => (df t).hasDerivAt)
    (fun t _ => hasDerivAt_id t) (dc.intervalIntegrable a b) intervalIntegrable_const
  simp only [fa,fb,zero_mul,sub_self,zero_sub,mul_one] at ibp
  have hi : IntervalIntegrable (fun t => deriv f t*Chebyshev.psi t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.continuousOn_mul dc.continuousOn
  have hj : IntervalIntegrable (fun t => deriv f t*t) volume a b := (dc.mul continuous_id).intervalIntegrable a b
  have identity : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * ArithmeticFunction.vonMangoldt n) -
      (∫ t in a..b, f t) = -(∫ t in a..b, deriv f t*(Chebyshev.psi t-t)) := by
    rw [parts,ibp]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hi hj]
    ring
  rw [identity,abs_neg,← Real.norm_eq_abs]
  have dpos : 0≤D := (abs_nonneg _).trans (hD a ⟨le_rfl,hab⟩)
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=D*V)
    (f:=fun t => deriv f t*(Chebyshev.psi t-t)) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      have h : t∈Icc a b := ⟨ht.1.le,ht.2⟩
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hD t h) (hV t h) (abs_nonneg _) dpos)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using bound

/-- The translated, rescaled von Mangoldt sum has error O(b^(63/64)),
uniform in the endpoints of the moving interval. -/
theorem hexagon_translated_prime_test (v : ℝ→ℝ) (hv : ContDiff ℝ 1 v)
    (v1 : v 1=0) (v2 : v 2=0) :
    ∃ C x₀ : ℝ, 0<C ∧ 0<x₀ ∧ ∀ a b : ℝ, x₀≤a → a<b →
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        v (1+((n:ℝ)-a)/(b-a)) * ArithmeticFunction.vonMangoldt n) -
      (b-a)*(∫ y in (1:ℝ)..2, v y)| ≤ C*b^(63/64:ℝ) := by
  obtain ⟨K,kp,asym⟩ := hexagon_chebyshev_power_saving
  obtain ⟨x₀,cut⟩ := eventually_atTop.1 asym
  have dc := hv.continuous_deriv (by decide)
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1:ℝ)≤2)) dc.abs.continuousOn
  let D := 1+|deriv v y|
  have dp : 0<D := by dsimp [D]; positivity
  refine ⟨D*K, max 1 x₀,mul_pos dp kp,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro a b ha hab
  have apos : 0<a := lt_of_lt_of_le zero_lt_one ((le_max_left 1 x₀).trans ha)
  let L := b-a
  have lp : 0<L := sub_pos.mpr hab
  let g := fun t : ℝ => 1+(t-a)/L
  let f := fun t : ℝ => v (g t)
  have ga : g a=1 := by simp [g]
  have gb : g b=2 := by dsimp [g,L]; rw [div_self lp.ne']; norm_num
  have fd : ContDiff ℝ 1 f := hv.comp (by dsimp [g]; fun_prop)
  have d (t : ℝ) : HasDerivAt g (1/L) t := by
    simpa only [g,one_div,id_eq] using (((hasDerivAt_id t).sub_const a).div_const L).const_add 1
  have dg (t : ℝ) : deriv f t=deriv v (g t)*(1/L) :=
    (((hv.differentiable one_ne_zero (g t)).hasDerivAt).comp t (d t)).deriv
  have cap (t : ℝ) (ht : t∈Icc a b) : |deriv f t|≤D/L := by
    have mem : g t∈Icc (1:ℝ) 2 := by
      dsimp [g]
      constructor
      · linarith [div_nonneg (sub_nonneg.mpr ht.1) lp.le]
      · have := (div_le_one lp).mpr (show t-a≤L by dsimp [L]; linarith [ht.2]); linarith
    rw [dg,abs_mul,abs_of_pos (one_div_pos.mpr lp),mul_one_div]
    exact div_le_div_of_nonneg_right ((hmax mem).trans (by dsimp [D]; linarith)) lp.le
  have V (t : ℝ) (ht : t∈Icc a b) : |Chebyshev.psi t-t|≤K*b^(63/64:ℝ) :=
    (cut t (((le_max_right 1 x₀).trans ha).trans ht.1)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (apos.le.trans ht.1) ht.2 (by norm_num)) kp.le)
  have main := hexagon_abel_interval apos.le hab.le f fd
    (by simpa [f,ga] using v1) (by simpa [f,gb] using v2) cap V
  have eqint : (∫ t in a..b, f t)=L*(∫ y in (1:ℝ)..2, v y) := by
    have eq (t : ℝ) : g t=t/L-(a/L-1) := by dsimp [g]; ring
    simp only [f,eq,intervalIntegral.integral_comp_div_sub v lp.ne',smul_eq_mul]
    rw [show a/L-(a/L-1)=1 by ring,show b/L-(a/L-1)=2 by dsimp [L]; field_simp; ring]
  rw [eqint] at main
  refine main.trans_eq ?_
  change D/L*(K*b^(63/64:ℝ))*L=(D*K)*b^(63/64:ℝ)
  field_simp

/-- Removing the even prime powers from an arbitrary bounded test in an
interval above two has a uniform square-root error. -/
private theorem hexagon_discard_even {U : ℕ} (up : 0<U) (s : Finset ℕ)
    (f : ℕ→ℝ) {D : ℝ} (dp : 0<D) (cap : ∀ n∈s, |f n|≤D)
    (range : ∀ n∈s, 2<n ∧ n≤U) :
    |(∑ n∈s.filter Odd, f n*ArithmeticFunction.vonMangoldt n) -
      ∑ n∈s, f n*ArithmeticFunction.vonMangoldt n| ≤ D*(2*Real.sqrt U*Real.log U) := by
  classical
  let E := s.filter (fun n => ¬Odd n)
  let F := fun n : ℕ => |f n|/D
  have sum := Finset.sum_filter_add_sum_filter_not s Odd (fun n => f n*ArithmeticFunction.vonMangoldt n)
  have inv : (∑ n∈s.filter Odd, f n*ArithmeticFunction.vonMangoldt n) -
      ∑ n∈s, f n*ArithmeticFunction.vonMangoldt n =
      -(∑ n∈E, f n*ArithmeticFunction.vonMangoldt n) := by dsimp [E]; linarith only [sum]
  have bound := GoldbachSpectral435.exceptional_mass U up E F
    (fun n hn => (range n (Finset.mem_filter.mp hn).1).2)
    (fun n hn => (div_le_one dp).mpr (cap n (Finset.mem_filter.mp hn).1))
    (fun n hn hp => False.elim ((Finset.mem_filter.mp hn).2
      (hp.odd_of_ne_two (by have := (range n (Finset.mem_filter.mp hn).1).1; omega))))
  rw [inv,abs_neg]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ = D*(∑ n∈E, ConditionalGoldbach.mangoldt n*F n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      dsimp [ConditionalGoldbach.mangoldt,F]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bound dp.le

/-- Odd-index version of the translated smooth asymptotic. Both errors are
uniform in the moving endpoints and use the true von Mangoldt function. -/
theorem hexagon_translated_odd_prime_test (v : ℝ→ℝ) (hv : ContDiff ℝ 1 v)
    (v1 : v 1=0) (v2 : v 2=0) :
    ∃ C D x₀ : ℝ, 0<C ∧ 0<D ∧ 0<x₀ ∧ ∀ a b : ℝ, x₀≤a → a<b →
    |(∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Odd,
        v (1+((n:ℝ)-a)/(b-a)) * ArithmeticFunction.vonMangoldt n) -
      (b-a)*(∫ y in (1:ℝ)..2, v y)| ≤ C*b^(63/64:ℝ) + D*Real.sqrt b*Real.log b := by
  obtain ⟨C,x₀,cp,xp,all⟩ := hexagon_translated_prime_test v hv v1 v2
  obtain ⟨K,cap⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (1:ℝ) 2) hv.continuous.continuousOn
  let D := 1+|K|
  have dp : 0<D := by dsimp [D]; positivity
  refine ⟨C,2*D,max 3 x₀,cp,by positivity,by positivity,?_⟩
  intro a b ha hab
  have a3 := (le_max_left 3 x₀).trans ha
  have bp : 0<b := by linarith
  have b3 : 3≤⌊b⌋₊ := (Nat.le_floor_iff bp.le).mpr (by push_cast; linarith)
  have bounds (n : ℕ) (hn : n∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := Finset.mem_Ioc.mp hn
  let f := fun n : ℕ => v (1+((n:ℝ)-a)/(b-a))
  have err := hexagon_discard_even (U:=⌊b⌋₊) (by omega) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) f dp
    (fun n hn => by
      have lo : a < (n:ℝ) := (Nat.floor_lt (by linarith)).mp (bounds n hn).1
      have hi : (n:ℝ) ≤ b := (Nat.le_floor_iff bp.le).mp (bounds n hn).2
      have mem : 1+((n:ℝ)-a)/(b-a) ∈ Icc (1:ℝ) 2 := by
        constructor
        · linarith [div_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hab.le)]
        · have := (div_le_one (sub_pos.mpr hab)).mpr (by linarith : (n:ℝ)-a≤b-a); linarith
      exact (show |f n|≤K from cap _ mem).trans (by dsimp [D]; linarith [le_abs_self K]))
    (fun n hn => ⟨by
      have h : 3≤⌊a⌋₊ := (Nat.le_floor_iff (by linarith : 0≤a)).mpr (by push_cast; linarith)
      have := (bounds n hn).1
      omega, (bounds n hn).2⟩)
  have h := all a b ((le_max_right 3 x₀).trans ha) hab
  have fb := Nat.floor_le bp.le
  have pos : 1≤(⌊b⌋₊:ℝ) := by exact_mod_cast (show 1≤⌊b⌋₊ by omega)
  have sq := Real.sqrt_le_sqrt fb
  have lg := Real.log_le_log (by linarith) fb
  have cmp : D*(2*Real.sqrt (⌊b⌋₊:ℝ)*Real.log (⌊b⌋₊:ℝ)) ≤ (2*D)*Real.sqrt b*Real.log b := by
    rw [← mul_assoc,← mul_assoc,mul_comm D (2:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left sq (by positivity)) lg
      (Real.log_nonneg pos) (by positivity)
  have tri := abs_sub_le (∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Odd, f n*ArithmeticFunction.vonMangoldt n)
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n*ArithmeticFunction.vonMangoldt n) ((b-a)*(∫ y in (1:ℝ)..2, v y))
  exact tri.trans ((add_le_add (err.trans cmp) h).trans_eq (add_comm ..))

end BandCollapse
