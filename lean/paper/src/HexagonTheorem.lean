import HexagonTestRow
import HexagonOriginalNorm
import HexagonDyadicDensity
import HexagonLogPowers

/-! # Hexagon's simultaneous dyadic norm and two-prime representation theorem -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Finset Set Filter
namespace BandCollapse

/-- In each sufficiently large dyadic integer block, many even moduli
simultaneously have many distinct prime pairs with a small prime and a
large norm on the original Li–Liu space. -/
theorem hexagon_dyadic_prime_pairs_and_original_norm {D ε : ℝ} (Dp : 0<D) (ep : 0<ε) (e1 : ε<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∃ G : Finset ℕ,
      G ⊆ Finset.Icc X (2*X) ∧ (X:ℝ)*Real.exp (-((Real.log X)^ε)) ≤ G.card ∧
      ∀ N∈G, Even N ∧
        (Real.log N)^D ≤ ((hexagonSmallPrimes N ⌊(Real.log N)^C⌋₊).card:ℝ) ∧
        ∃ inst : NeZero N, ∃ ha : alpha N<beta,
          (Real.log N)^D < Real.sqrt N*‖@residualOperator (alpha N) ha N inst‖ := by
  let d := ε/3
  have dp : 0<d := by dsimp [d]; positivity
  have de : d<ε := by dsimp [d]; linarith
  obtain ⟨u,up,gap,drop⟩ := hexagon_dyadic_parameter dp (D+10)
  let m := d*(u+1)
  have mp : 0 < m := mul_pos dp (by linarith)
  obtain ⟨c,cp,rows⟩ := hexagon_normalized_positive_row up drop
  obtain ⟨K,kp,F,transfer⟩ := hexagon_original_operator_transfer
  obtain ⟨A,ap,Y,count⟩ := hexagon_count_from_positive_average
  obtain ⟨Y₀,large⟩ := evenEventually_large
  let y := fun X : ℕ => Real.log (X:ℝ)
  let castTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have yg := Real.tendsto_log_atTop.comp castTop
  have zg := (tendsto_rpow_atTop dp).comp yg
  have hg := (tendsto_rpow_atTop (by linarith : 0<u)).comp zg
  have mg := (tendsto_rpow_atTop mp).comp yg
  have small := hexagon_primorial_dyadic_power_scale dp (de.trans e1) (by norm_num : (0:ℝ)<1) 0 m 40 (by norm_num)
  have margins := hexagon_logarithmic_point_margins dp (de.trans e1) up Dp cp kp (by linarith only [gap])
  refine ⟨m+1,by positivity,?_⟩
  filter_upwards [zg.eventually rows,zg.eventually_gt_atTop 2,yg.eventually margins,
    hexagon_dyadic_arithmetic_margins dp de e1 mp A ap,yg.eventually_gt_atTop 3,
    hg.eventually_ge_atTop 1,castTop.eventually small,eventually_ge_atTop (max (max F Y) (max Y₀ 4))] with X rr z2 mr num y3 h1 sm big
  let z := (y X)^d
  let M := z^(u+1)
  let H := z^u
  let q := primorial ⌊z⌋₊
  let U := ⌊2*M⌋₊
  let L := c*H/Real.log z
  have yp : 0<y X := by change 3<y X at y3; linarith
  have md : M=(y X)^m := (Real.rpow_mul yp.le d (u+1)).symm
  have Mp : 0<M := by rw [md]; positivity
  have Hp : 0<H := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos yp _) _
  have lz := Real.log_pos (show 1<z by change 2<z at z2; linarith)
  have Lp : 0<L := div_pos (mul_pos cp Hp) lz
  have X4 := ((le_max_right Y₀ 4).trans (le_max_right _ _)).trans big
  have Xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have Xf := ((le_max_left F Y).trans (le_max_left _ _)).trans big
  have Xy := ((le_max_right F Y).trans (le_max_left _ _)).trans big
  have Xlarge := ((le_max_left Y₀ 4).trans (le_max_right _ _)).trans big
  obtain ⟨a,B,l,r,ea,ml,lr,rm,len,smooth,supp,unit,row⟩ := rr
  change M≤l at ml
  change r≤2*M at rm
  change r-l≤H at len
  change L<hexagonUnitBias q U a B at row
  change 1≤L ∧ (2*y X)^D+((U.sqrt*Nat.log 2 U:ℕ):ℝ)<(L/48)/(Real.log U*(2*y X)) ∧
    K*M^2*(2*y X)^(2*D)<H*(L/48)^2 at mr
  obtain ⟨L1,prime,norm⟩ := mr
  change 4≤q ∧ _ at num
  rw [← md] at num
  obtain ⟨q4,q3,u3,u1,ux,qs,us,logs,rest⟩ := num
  have budget := rest L L1
  change 4*q≤3*X at q3
  change 2<z at z2
  have two := Nat.prime_two.dvd_primorial_iff.mpr ((Nat.le_floor_iff (by linarith : 0≤z)).mpr (by linarith : (2:ℝ)≤z))
  let _ : NeZero q := ⟨by omega⟩
  have hB := fun x : ℝ => (unit x).1
  have cap (x : ℝ) : 0≤B x ∧ B x≤1 := ⟨hB x,(le_abs_self _).trans (unit x).2.1⟩
  have clip (n : ℕ) (hn : U<n) : B n=0 := by
    have hi := (Nat.floor_lt (by positivity : 0≤2*M)).mp hn
    exact supp _ (fun h => (not_lt_of_ge (h.2.trans rm)) hi)
  have out := count X q U a Xy q4 (by omega) u3 u1 ux qs us logs B cap clip L Lp row.le budget.1 q3
  let G := ((hexagonDyadicClass X q a).filter (fun N => L/48<hexagonBias N B)) \ hexagonPowerExceptions X U
  refine ⟨G,fun N hN => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hN).1).1).1,?_,?_⟩
  · rw [Real.exp_neg,← div_eq_mul_inv]
    exact budget.2.trans out
  intro N hn
  obtain ⟨good,exception⟩ := mem_sdiff.mp hn
  obtain ⟨cls,bias⟩ := mem_filter.mp good
  have bounds := Finset.mem_Icc.mp (mem_filter.mp cls).1
  have even := hexagon_dyadic_even (even_iff_two_dvd.mpr two) ea cls
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have nlog := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have loglo : y X≤Real.log N := Real.log_le_log Xp (by exact_mod_cast bounds.1)
  have loghi : Real.log N≤2*y X := by
    have h := Real.log_le_log np (by exact_mod_cast bounds.2 : (N:ℝ)≤2*X)
    rw [Real.log_mul (by norm_num) Xp.ne'] at h
    change 3<y X at y3
    change Real.log N≤Real.log 2 + y X at h
    linarith [Real.log_two_lt_d9]
  have window : 40*M≤(X:ℝ) := by simpa [md,y] using sm
  have smallM : M<(N:ℝ)/20 := by
    have nx : (X:ℝ)≤N := by exact_mod_cast bounds.1
    linarith only [nx,window,Mp]
  have uN : 2*U<N := by
    have uceil : (U:ℝ)≤2*M := Nat.floor_le (by positivity)
    exact_mod_cast (show 2*(U:ℝ)<(N:ℝ) by linarith)
  have prec := hexagon_prime_pair_bound u1 uN bounds.2 exception B (fun n => cap n) clip
  have ulim : U≤⌊(Real.log N)^(m+1)⌋₊ := by
    apply Nat.floor_le_floor
    rw [md,Real.rpow_add_one nlog.ne']
    calc
      2*(y X)^m ≤ (y X)^m*(y X) := by
        rw [mul_comm (y X ^ m)]
        apply mul_le_mul_of_nonneg_right (by change 3<y X at y3; linarith) (by positivity)
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow yp.le loglo mp.le) loglo yp.le (by positivity)
  have incl : hexagonSmallPrimes N U ⊆ hexagonSmallPrimes N ⌊(Real.log N)^(m+1)⌋₊ := by
    apply filter_subset_filter
    exact Finset.Icc_subset_Icc_right ulim
  have ulog := Real.log_pos (by exact_mod_cast u1 : (1:ℝ)<U)
  have rel : (Real.log N)^D ≤ (2*y X)^D := Real.rpow_le_rpow nlog.le loghi Dp.le
  have qp : 0<L/48 := by positivity
  have divs : (L/48)/(Real.log U*(2*y X)) ≤ hexagonBias N B/(Real.log U*Real.log N) :=
    div_le_div₀ (qp.trans bias).le bias.le (mul_pos ulog nlog) (mul_le_mul_of_nonneg_left loghi ulog.le)
  have repr : (Real.log N)^D≤((hexagonSmallPrimes N U).card:ℝ) := by linarith only [rel,prime,divs,prec]
  refine ⟨even,repr.trans (by exact_mod_cast Finset.card_le_card incl),?_⟩
  let _ : NeZero N := ⟨by omega⟩
  have ha := (large_parameters (large N (Xlarge.trans bounds.1) even)).2.2
  refine ⟨inferInstance,ha,?_⟩
  have hH : H≤M := by
    have hm : M=H*z := Real.rpow_add_one (by change 2<z at z2; linarith : z≠0) _
    rw [hm]; exact le_mul_of_one_le_right Hp.le (by change 2<z at z2; linarith)
  have tr := transfer N (Xf.trans bounds.1) even ha H M l r h1 hH smallM ml lr rm len B smooth supp (fun x => (unit x).2)
  let T := ‖@residualOperator (alpha N) ha N _‖
  have nT : 0≤T := norm_nonneg _
  change H*hexagonBias N B^2 ≤ K*M^2*N*T^2 at tr
  have b2 := pow_le_pow_left₀ qp.le bias.le 2
  have eqp : (2*y X)^(2*D)=((2*y X)^D)^2 := by rw [mul_comm 2 D,Real.rpow_mul (by positivity),Real.rpow_two]
  rw [eqp] at norm
  have sq : ((2*y X)^D)^2 < (Real.sqrt N*T)^2 := by
    apply (mul_lt_mul_iff_right₀ (show 0<K*M^2 by positivity)).mp
    rw [mul_pow,Real.sq_sqrt np.le]
    calc
      _ < _ := norm
      _ ≤ H*hexagonBias N B^2 := mul_le_mul_of_nonneg_left b2 Hp.le
      _ ≤ _ := tr.trans_eq (by ring)
  exact rel.trans_lt ((sq_lt_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) nT)).mp sq)

end BandCollapse
