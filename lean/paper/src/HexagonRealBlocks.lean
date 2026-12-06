import HexagonTheorem

/-! # Hexagon's lower density on every sufficiently large real dyadic block -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Filter
namespace BandCollapse

/-- Hexagon Theorem 6.1 (Theorem 1.1 of the source). Each modulus in
the indicated set has the prime representations and the large original
operator norm simultaneously. The base of the dyadic interval is real. -/
theorem hexagon_prime_pairs_and_original_norm {D ε : ℝ} (Dp : 0<D) (ep : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∃ G : Finset ℕ,
      (∀ N∈G, X≤(N:ℝ) ∧ (N:ℝ)≤2*X) ∧ X*Real.exp (-(Real.log X ^ ε)) ≤ G.card ∧
      ∀ N∈G, Even N ∧
        (Real.log N)^D ≤ ((hexagonSmallPrimes N ⌊(Real.log N)^C⌋₊).card:ℝ) ∧
        ∃ inst : NeZero N, ∃ ha : alpha N<beta,
          (Real.log N)^D < Real.sqrt N*‖@residualOperator (alpha N) ha N inst‖ := by
  let δ := min (ε/2) (1/2)
  have dp : 0<δ := lt_min (by linarith) (by norm_num)
  have de : δ<ε := (min_le_left ..).trans_lt (by linarith)
  have d1 : δ<1 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨C,cp,main⟩ := hexagon_dyadic_prime_pairs_and_original_norm Dp dp d1
  have lg := Real.tendsto_log_atTop
  have s := (tendsto_rpow_atTop dp).comp lg
  have hfloor := tendsto_nat_floor_atTop (α:=ℝ)
  refine ⟨C,cp,?_⟩
  filter_upwards [hfloor.eventually main,hfloor.eventually_ge_atTop 2,eventually_gt_atTop (4:ℝ),
    lg.eventually (hexagon_eventually_power_gap de 2),lg.eventually (hexagon_eventually_power_gap d1 2),
    s.eventually_gt_atTop (Real.log 4)] with X hx k2 x4 gap margin lg4
  let k := ⌊X⌋₊
  let y := Real.log X
  obtain ⟨G,inc,size,each⟩ := hx
  refine ⟨G.erase k,?_,?_,fun N hn => each N (Finset.mem_of_mem_erase hn)⟩
  · intro N hn
    have b := Finset.mem_Icc.mp (inc (Finset.mem_of_mem_erase hn))
    have h : k<N := lt_of_le_of_ne b.1 (Finset.ne_of_mem_erase hn).symm
    have low : (k:ℝ)+1≤N := by exact_mod_cast (show k+1≤N by omega)
    have high : (N:ℝ)≤2*k := by exact_mod_cast b.2
    exact ⟨(Nat.lt_floor_add_one X).le.trans low,high.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))⟩
  have xp : 0<X := by linarith
  have kp : 1<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have yk := Real.log_pos kp
  have yl : Real.log k≤y := Real.log_le_log (by linarith) (Nat.floor_le xp.le)
  have zp := Real.rpow_le_rpow yk.le yl dp.le
  have half : X/2≤(k:ℝ) := by linarith only [Nat.lt_floor_add_one X,x4]
  let P := Real.exp (-(y^δ))
  have pp : 0<P := Real.exp_pos _
  have lb : X/2*P≤(G.card:ℝ) :=
    (mul_le_mul half (Real.exp_le_exp.mpr (neg_le_neg zp)) pp.le (by positivity)).trans size
  have g : 2*y^δ<y^ε := gap
  have m : 2*y^δ<y := by simpa only [Real.rpow_one] using margin
  have big : Real.log 4<y^δ := lg4
  have ep4 : 4*Real.exp (-(y^ε)) ≤ P := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [g,big])
  have xP : 4≤X*P := by
    change 4≤X*Real.exp (-(y^δ))
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4),← Real.exp_log xp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change Real.log 4 ≤ y + -(y^δ)
    linarith only [m,big]
  have budget : 4*(X*Real.exp (-(y^ε)))≤X*P := by
    calc
      _ = X*(4*Real.exp (-(y^ε))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ep4 xp.le
  have lost : G.card≤(G.erase k).card+1 := by
    by_cases hk : k∈G
    · rw [Finset.card_erase_of_mem hk]; omega
    · rw [Finset.erase_eq_of_notMem hk]; omega
  have lost' : (G.card:ℝ)≤((G.erase k).card:ℝ)+1 := by exact_mod_cast lost
  change X*Real.exp (-(y^ε)) ≤ _
  linarith only [budget,lb,lost',xP]

end BandCollapse
