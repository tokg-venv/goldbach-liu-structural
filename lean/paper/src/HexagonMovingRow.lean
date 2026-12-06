import HexagonShortInterval

/-! # The smooth main term of each negative sieve row -/
set_option autoImplicit false
noncomputable section
open Set Finset Filter MeasureTheory
namespace BandCollapse

private theorem mangoldt_interval_bound : ∃ K x₀ : ℝ, 0<K ∧ 0<x₀ ∧
    ∀ a b : ℝ, x₀≤a → a<b →
    (∑ n∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n) ≤
      (b-a)+K*b^(63/64:ℝ) := by
  obtain ⟨K,kp,good⟩ := hexagon_chebyshev_power_saving
  obtain ⟨X,cut⟩ := eventually_atTop.1 good
  refine ⟨2*K,max 1 X,by positivity,by positivity,?_⟩
  intro a b ha hab
  have ap : 0<a := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans ha)
  have ax := (le_max_right 1 X).trans ha
  have bp := ap.trans hab
  have eq := Finset.sum_Ioc_consecutive (fun n : ℕ => ArithmeticFunction.vonMangoldt n) (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab.le)
  have delta : (∑ n∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n) =
      Chebyshev.psi b-Chebyshev.psi a := by
    unfold Chebyshev.psi
    linarith only [eq]
  rw [delta]
  have pa := (abs_le.mp (cut a ax)).1
  have pb := (abs_le.mp (cut b (ax.trans hab.le))).2
  have order := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ap.le hab.le (by norm_num : (0:ℝ)≤63/64)) kp.le
  linarith

/-- Uniform main term for the translated odd-prime test after multiplication
by a second, slowly varying smooth weight. This is the inner sum at t=a+m. -/
theorem hexagon_weighted_odd_prime_row (w v : ℝ→ℝ) (hv : ContDiff ℝ 1 v)
    (v1 : v 1=0) (v2 : v 2=0) (vmass : ∫ y in (1:ℝ)..2, v y=1)
    {W D : ℝ} (wp : 0<W) (dp : 0<D) (cap : ∀ x, |w x|≤W)
    (lip : ∀ x y, |w x-w y| ≤ D*|x-y|) :
    ∃ C x₀ : ℝ, 0<C ∧ 0<x₀ ∧ ∀ a b M : ℝ, x₀≤a → a<b → b-a≤M →
    |(∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Odd,
        w (n/M)*v (1+((n:ℝ)-a)/(b-a))*ArithmeticFunction.vonMangoldt n) -
      (b-a)*w ((2*a-b)/M)| ≤ C*((b-a)^2/M+b^(63/64:ℝ)+Real.sqrt b*Real.log b) := by
  obtain ⟨A,B,x₁,ap,bp,x1,mean⟩ := hexagon_translated_odd_prime_test v hv v1 v2
  obtain ⟨K,x₂,kp,x2,mass⟩ := mangoldt_interval_bound
  obtain ⟨V,vb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (1:ℝ) 2) hv.continuous.continuousOn
  let J := 2*D*(1+|V|)
  have jp : 0<J := by dsimp [J]; positivity
  let C := J+J*K+W*A+W*B
  refine ⟨C,max 2 (max x₁ x₂),by dsimp [C]; positivity,lt_of_lt_of_le (by norm_num) (le_max_left ..),?_⟩
  intro a b M ha hab hM
  let L := b-a
  have lp : 0<L := sub_pos.mpr hab
  have mp := lp.trans_le hM
  have a2 := (le_max_left 2 (max x₁ x₂)).trans ha
  have abp : 0<a := by linarith
  have bpos := abp.trans hab
  have lgb := Real.log_nonneg (by linarith : 1≤b)
  let S := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  let F := fun n : ℕ => v (1+((n:ℝ)-a)/L)*ArithmeticFunction.vonMangoldt n
  let w₀ := w ((2*a-b)/M)
  have point (n : ℕ) (hn : n∈S) : |(w (n/M)-w₀)*F n| ≤ J*(L/M)*ArithmeticFunction.vonMangoldt n := by
    have lo : a<(n:ℝ) := (Nat.floor_lt abp.le).mp (Finset.mem_Ioc.mp hn).1
    have hi : (n:ℝ)≤b := (Nat.le_floor_iff bpos.le).mp (Finset.mem_Ioc.mp hn).2
    have pos : 0≤(n:ℝ)-(2*a-b) := by linarith
    have wr := lip (n/M) ((2*a-b)/M)
    rw [← sub_div,abs_div,abs_of_pos mp,abs_of_nonneg pos] at wr
    have normw : |w (n/M)-w₀| ≤ D*(2*L/M) :=
      wr.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by dsimp [L]; linarith) mp.le) dp.le)
    have mem : 1+((n:ℝ)-a)/L ∈ Icc (1:ℝ) 2 := by
      constructor
      · linarith [div_nonneg (sub_nonneg.mpr lo.le) lp.le]
      · have := (div_le_one lp).mpr (show (n:ℝ)-a≤L by dsimp [L]; linarith); linarith
    have vf : |v (1+((n:ℝ)-a)/L)| ≤ 1+|V| := (vb _ mem).trans (by linarith [le_abs_self V])
    simp only [F,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      _ ≤ (D*(2*L/M))*((1+|V|)*ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul normw (mul_le_mul_of_nonneg_right vf ArithmeticFunction.vonMangoldt_nonneg) (by positivity) (by positivity)
      _ = _ := by dsimp [J]; ring
  have m := mass a b (((le_max_right _ x₂).trans (le_max_right 2 _)).trans ha) hab
  have less : (∑ n∈S.filter Odd, ArithmeticFunction.vonMangoldt n) ≤ ∑ n∈S, ArithmeticFunction.vonMangoldt n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have first : |∑ n∈S.filter Odd, (w (n/M)-w₀)*F n| ≤ J*(L/M)*(L+K*b^(63/64:ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (fun n hn => point n (mem_filter.mp hn).1)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (less.trans m) (by positivity))
  have last := mean a b (((le_max_left x₁ _).trans (le_max_right 2 _)).trans ha) hab
  rw [vmass,mul_one] at last
  have last' : |w₀*((∑ n∈S.filter Odd, F n)-L)| ≤ W*(A*b^(63/64:ℝ)+B*Real.sqrt b*Real.log b) := by
    rw [abs_mul]
    exact mul_le_mul (cap _) last (abs_nonneg _) wp.le
  have eq : (∑ n∈S.filter Odd, w (n/M)*v (1+((n:ℝ)-a)/L)*ArithmeticFunction.vonMangoldt n)-L*w₀ =
      (∑ n∈S.filter Odd,(w (n/M)-w₀)*F n) + w₀*((∑ n∈S.filter Odd,F n)-L) := by
    simp_rw [sub_mul]; rw [sum_sub_distrib,← mul_sum,mul_sub]
    simp only [F,mul_assoc]; ring
  rw [eq]
  refine (abs_add_le ..).trans ((add_le_add first last').trans ?_)
  have hsmall : L/M ≤ 1 := (div_le_one mp).mpr hM
  have q := mul_le_of_le_one_left (by positivity : 0≤K*b^(63/64:ℝ)) hsmall
  have U : J≤C := by dsimp [C]; linarith [mul_pos jp kp,mul_pos wp ap,mul_pos wp bp]
  have Vb : J*K+W*A≤C := by dsimp [C]; nlinarith [mul_pos wp bp]
  have wb : W*B≤C := by dsimp [C]; nlinarith [mul_pos jp kp,mul_pos wp ap]
  calc
    _ ≤ J*(L^2/M)+(J*K+W*A)*b^(63/64:ℝ)+(W*B)*(Real.sqrt b*Real.log b) := by
      calc
        _ = J*(L^2/M)+J*((L/M)*(K*b^(63/64:ℝ)))+W*(A*b^(63/64:ℝ)+B*Real.sqrt b*Real.log b) := by ring
        _ ≤ J*(L^2/M)+J*(K*b^(63/64:ℝ))+W*(A*b^(63/64:ℝ)+B*Real.sqrt b*Real.log b) := by gcongr
        _ = _ := by ring
    _ ≤ C*(L^2/M)+C*b^(63/64:ℝ)+C*(Real.sqrt b*Real.log b) := by gcongr
    _ = _ := by ring
end BandCollapse
