import LiLiuLargestProfile
import HexagonRealBlocks

/-! # Dyadic restrictions on the largest Li–Liu profile -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Filter
namespace BandCollapse

/-- The quarter-width cap and the spectral root jointly bound the allowed
height. Equality in the scalar bound occurs when r=3/4. -/
theorem liLiu_capped_width_le_third {r : ℝ} (hr : 0≤r) :
    3*min (1/4) ((1-Real.sqrt (1-r))/2) ≤ r := by
  by_cases cap : 3/4 ≤ r
  · linarith only [cap,min_le_left (1/4:ℝ) ((1-Real.sqrt (1-r))/2)]
  have s := Real.sq_sqrt (by linarith : 0≤1-r)
  have sn := Real.sqrt_nonneg (1-r)
  have half : 1/2 ≤ Real.sqrt (1-r) := by nlinarith only [s,cap,sn]
  have one : Real.sqrt (1-r) ≤ 1 := by nlinarith only [s,hr,sn]
  have gap := mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr half)
  nlinarith only [gap,s,min_le_right (1/4:ℝ) ((1-Real.sqrt (1-r))/2)]

private theorem min_one_ratio_le_four_width (r : ℝ) :
    min 1 r ≤ 4*min (1/4) ((1-Real.sqrt (1-r))/2) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤4)]
  apply le_min
  · norm_num
  · by_cases big : 1≤r
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 1-r≤0),min_eq_left big]
      norm_num
    · rw [min_eq_right (le_of_not_ge big)]
      nlinarith only [Real.sq_sqrt (by linarith : 0≤1-r),sq_nonneg (1-Real.sqrt (1-r))]

private theorem profile_scale_identities {N : ℕ} [NeZero N] (four : 4≤N) (ha : alpha N<beta) :
    let A := (N:ℝ)*ConditionalGoldbach.singularSeries N/(Real.log N)^3
    let η := min (1/4) (spectralWidthFromBound N ‖residualOperator ha N‖)
    largestLiLiuProfile N^2 = η*A ∧ spectralScale N^2*A = ConditionalGoldbach.singularSeries N^2 := by
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lp := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have sp := ConditionalGoldbach.singularSeries_pos N
  have e := (largestLiLiuProfile_at four ha).2.1
  dsimp only
  constructor
  · unfold zeroFreeWidth at e
    field_simp [lp.ne',np.ne',sp.ne'] at e ⊢
    linarith only [e]
  · rw [spectralScale_sq N np sp.le lp.le]
    field_simp [np.ne',lp.ne']

/-- Either a small admissibility cap or a large normalized norm can limit
the height; conversely these two quantities give a pointwise lower bound. -/
theorem largest_profile_square_lower {N : ℕ} [NeZero N] (four : 4≤N) (ha : alpha N<beta) :
    min ((N:ℝ)*ConditionalGoldbach.singularSeries N/(Real.log N)^3)
      ((ConditionalGoldbach.singularSeries N/‖residualOperator ha N‖)^2) ≤ 4*largestLiLiuProfile N^2 := by
  let M := ‖residualOperator ha N‖
  let η := min (1/4) (spectralWidthFromBound N M)
  let A := (N:ℝ)*ConditionalGoldbach.singularSeries N/(Real.log N)^3
  obtain ⟨identity,normscale⟩ := profile_scale_identities four ha
  have cap : min 1 (spectralScale N^2/M^2) ≤ 4*η := min_one_ratio_le_four_width _
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lp := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have ap : 0≤A := (div_pos (mul_pos np (ConditionalGoldbach.singularSeries_pos N)) (pow_pos lp _)).le
  have prod := mul_le_mul_of_nonneg_right cap ap
  rw [min_mul_of_nonneg _ _ ap,one_mul] at prod
  have factor : spectralScale N^2/M^2*A=(ConditionalGoldbach.singularSeries N/M)^2 := by
    rw [div_pow,←normscale]
    ring
  rw [factor] at prod
  exact prod.trans_eq (by rw [identity]; ring)

/-- This bound applies to the maximal candidate itself, even in the absence
of a divergent admissible profile. -/
theorem largest_profile_norm_bound {N : ℕ} [NeZero N] (four : 4≤N) (ha : alpha N<beta) :
    Real.sqrt 3 * largestLiLiuProfile N * ‖residualOperator ha N‖ ≤ ConditionalGoldbach.singularSeries N := by
  let M := ‖residualOperator ha N‖
  let η := min (1/4) (spectralWidthFromBound N M)
  let A := (N:ℝ)*ConditionalGoldbach.singularSeries N/(Real.log N)^3
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lp := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have sp := ConditionalGoldbach.singularSeries_pos N
  have mp : 0<M := norm_pos_iff.mpr (original_residualOperator_ne_zero four (one_div_pos.mpr lp) ha)
  have ap : 0<A := div_pos (mul_pos np sp) (pow_pos lp _)
  obtain ⟨identity,normscale⟩ := profile_scale_identities four ha
  have cap : 3*η ≤ spectralScale N^2/M^2 := liLiu_capped_width_le_third (by positivity)
  have prod := mul_le_mul_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos mp)).mp cap) ap.le
  change Real.sqrt 3 * largestLiLiuProfile N*M ≤ _
  apply le_of_sq_le_sq _ sp.le
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),identity]
  linarith only [prod,normscale,show 3*(η*A)*M^2=(3*η*M^2)*A by ring]

/-- Every sufficiently large dyadic interval contains many even moduli where
the maximum pointwise height falls below sqrt(N)/log(N)^D. The same moduli
have the prime representations supplied by the Hexagon theorem. -/
theorem hexagon_many_small_largest_profiles {D ε : ℝ} (hd : 0<D) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∃ G : Finset ℕ,
      (∀ N∈G, X≤(N:ℝ) ∧ (N:ℝ)≤2*X) ∧ X*Real.exp (-(Real.log X^ε))≤G.card ∧
      ∀ N∈G, Even N ∧
        (Real.log N)^(D+2) ≤ ((hexagonSmallPrimes N ⌊(Real.log N)^C⌋₊).card:ℝ) ∧
        largestLiLiuProfile N < Real.sqrt N/(Real.log N)^D := by
  obtain ⟨C,cp,hex⟩ := hexagon_prime_pairs_and_original_norm (show 0<D+2 by linarith) he
  obtain ⟨L,cutoff⟩ := eventually_atTop.mp GoldbachSpectral.eventually_small_series
  refine ⟨C,cp,?_⟩
  filter_upwards [hex,eventually_ge_atTop (max (L:ℝ) 4)] with X hG hx
  obtain ⟨G,geo,size,good⟩ := hG
  refine ⟨G,geo,size,?_⟩
  intro N mem
  obtain ⟨even,primes,inst,ha,mass⟩ := good N mem
  let := inst
  have lb := hx.trans (geo N mem).1
  have four : 4≤N := by exact_mod_cast (le_max_right (L:ℝ) 4).trans lb
  have hL : L≤N := by exact_mod_cast (le_max_left (L:ℝ) 4).trans lb
  obtain ⟨large,series⟩ := cutoff N hL
  have lg : 0<Real.log (N:ℝ) := by linarith
  have s_le : ConditionalGoldbach.singularSeries N ≤ Real.log N^2 := by
    rwa [GoldbachSpectral435.original_series]
  let M := ‖residualOperator ha N‖
  have hpos := largestLiLiuProfile_pos N
  have prod : largestLiLiuProfile N * M ≤ Real.log N^2 := by
    have sq3 : (1:ℝ)≤Real.sqrt 3 := by norm_num
    calc
      _ ≤ Real.sqrt 3 *(largestLiLiuProfile N*M) :=
        le_mul_of_one_le_left (mul_nonneg hpos.le (norm_nonneg _)) sq3
      _ ≤ _ := by rw [←mul_assoc]; exact (largest_profile_norm_bound four ha).trans s_le
  refine ⟨even,primes,(lt_div_iff₀ (Real.rpow_pos_of_pos lg _)).mpr ?_⟩
  have fact : (Real.log N)^(D+2) = (Real.log N)^D * (Real.log N)^2 := by
    rw [Real.rpow_add lg]
    norm_num
  rw [fact] at mass
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos lg)).mp
  calc
    largestLiLiuProfile N*(Real.log N)^D*(Real.log N)^2 < largestLiLiuProfile N*(Real.sqrt N*M) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left mass hpos
    _ = Real.sqrt N*(largestLiLiuProfile N*M) := by ring
    _ ≤ Real.sqrt N*(Real.log N)^2 := mul_le_mul_of_nonneg_left prod (Real.sqrt_nonneg _)

end BandCollapse
