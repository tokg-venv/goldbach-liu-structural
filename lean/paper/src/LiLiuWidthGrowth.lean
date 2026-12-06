import LiLiuSpectral

/-! # Restrictions on arbitrary candidate widths in the original Li–Liu hypothesis -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Filter
open scoped Topology
namespace BandCollapse

/-- One increasing sequence of even moduli, chosen independently of h.
Every h giving the original zero-free region is smaller on this sequence
than sqrt(N) divided by any fixed power of log(N), in the little-o sense. -/
theorem liLiu_common_profile_decay :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ i, Even (ns i)) ∧
      ∀ h, HypothesisS h → ∀ d : ℕ, Tendsto
        (fun i => Real.log (ns i)^d*h (ns i)/Real.sqrt (ns i)) atTop (𝓝 0) := by
  obtain ⟨ns,x,inc,data,zeros,cap⟩ :=
    GoldbachSpectral435.common_zero_sequence GoldbachSpectral435.Unconditional.local_GRH
  refine ⟨ns,inc,fun i => (data i).1,?_⟩
  intro h hS d
  have large := inc.tendsto_atTop.eventually (eventually_ge_atTop 4)
  have logSeries := inc.tendsto_atTop.eventually GoldbachSpectral.eventually_small_series
  have non (i : ℕ) (hi : 2≤Real.log (ns i)) : 0≤zeroFreeWidth (ns i) h := by
    unfold zeroFreeWidth
    exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
      (mul_nonneg (Nat.cast_nonneg _) (singularSeries_pos _).le)
  have decay : Tendsto (fun i => Real.log (ns i)^(2*d)*zeroFreeWidth (ns i) h) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (zeros (2*d))
    · filter_upwards [logSeries] with i hi
      exact mul_nonneg (pow_nonneg (by linarith [hi.1]) _) (non i hi.1)
    · filter_upwards [logSeries,cap h hS] with i hi bound
      exact mul_le_mul_of_nonneg_left bound (pow_nonneg (by linarith [hi.1]) _)
  have sqrtDecay := Real.continuous_sqrt.continuousAt.tendsto.comp decay
  apply squeeze_zero' _ _ (by simpa only [Real.sqrt_zero,Function.comp_def] using sqrtDecay)
  · filter_upwards [logSeries,large] with i hi hn
    exact div_nonneg (mul_nonneg (pow_nonneg (by linarith [hi.1]) _) (hS.1.1 _ (data i).1 hn).le)
      (Real.sqrt_nonneg _)
  · filter_upwards [logSeries,large] with i hi hn
    have np : 0<(ns i:ℝ) := by exact_mod_cast (show 0<ns i by omega)
    have lp : 0≤Real.log (ns i) := by linarith [hi.1]
    have sg : ConditionalGoldbach.singularSeries (ns i) ≤ Real.log (ns i)^3 := by
      rw [GoldbachSpectral435.original_series]
      exact hi.2.trans (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [hi.1]))
    have gain : h (ns i)^2 / (ns i:ℝ) ≤ zeroFreeWidth (ns i) h := by
      unfold zeroFreeWidth
      rw [div_le_div_iff₀ np (mul_pos np (singularSeries_pos _))]
      have b := mul_le_mul_of_nonneg_left sg (mul_nonneg (sq_nonneg (h (ns i))) np.le)
      linarith only [b]
    apply Real.le_sqrt_of_sq_le
    calc
      _ = Real.log (ns i)^(2*d)*(h (ns i)^2/(ns i:ℝ)) := by
        rw [div_pow,Real.sq_sqrt np.le,two_mul,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left gain (pow_nonneg lp _)

/-- No candidate bounded below by c sqrt(N)/(log N)^d at every sufficiently
large even modulus can satisfy the original spectral hypothesis. Arbitrary
oscillation above the lower bound is allowed. -/
theorem liLiu_no_S_of_profile_lower {h : ℕ → ℝ} (d : ℕ) {c : ℝ} (hc : 0<c)
    (lower : EvenEventually (fun N => c*Real.sqrt N/Real.log N^d ≤ h N)) : ¬HypothesisS h := by
  intro hs
  obtain ⟨ns,inc,even,decay⟩ := liLiu_common_profile_decay
  obtain ⟨L,valid⟩ := lower
  have small := (decay h hs d).eventually_lt_const hc
  obtain ⟨i,hn,large,hi⟩ := (small.and ((inc.tendsto_atTop.eventually (eventually_ge_atTop L)).and
    (inc.tendsto_atTop.eventually (eventually_ge_atTop 2)))).exists
  have pos : (1:ℝ)<ns i := by exact_mod_cast (show 1<ns i by omega)
  have lp := pow_pos (Real.log_pos pos) d
  have h1 := (div_le_iff₀ lp).mp (valid (ns i) large (even i))
  have h2 := (div_lt_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans pos))).mp hn
  linarith only [h1,h2]

end BandCollapse
