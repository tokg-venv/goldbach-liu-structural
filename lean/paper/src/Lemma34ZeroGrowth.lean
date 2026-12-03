import Mathlib
import Lemma34Growth
import Lemma34NearSum
import Lemma34FarSum
import Lemma34ZeroTerm
import Lemma34Region

set_option maxHeartbeats 1200000

/-!
# Logarithmic estimates for the zero-series growth bound

These are the quantitative logarithmic comparisons used when the three regions of the
zero series (`|gamma| < T/2`, `T/2 <= |gamma| < 2T`, `|gamma| >= 2T`, `T = |t|+2`) are
summed: the dyadic-index factors and the conductor/logarithms all reduce to the single
quantity `log(N T) * (1 + log T)`.  The final assembly of `zero_sum_growth` uses these
together with `sum_inv_one_add_abs_sub_le`, `sum_far_le` and `norm_Zchi_term_le`.
-/

namespace BandCollapse

open scoped BigOperators

theorem zeroGrowth_log_small_arg {N d T : ℝ} (hN1 : 1 ≤ N) (hT2 : 2 ≤ T)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    Real.log (d * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2)) ≤ 2 * Real.log (N * T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hx1 : (1 : ℝ) ≤ T / 2 := by linarith
  have hpow := pow_dyadicIndex_le hx1
  have hN0 : (0 : ℝ) < N := by linarith
  have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
  have hdpos : (0 : ℝ) < d := by linarith
  have harg0 : (0 : ℝ) < d * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2) := by positivity
  have hle : d * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2) ≤ 2 * (N * T) := by
    have h2 : (2 : ℝ) ^ dyadicIndex (T / 2) + 2 ≤ 2 * T := by nlinarith [hpow]
    nlinarith [hdN, hdpos, hN0, h2]
  have hlogle := Real.log_le_log harg0 hle
  have hsplit : Real.log (2 * (N * T)) = Real.log 2 + Real.log (N * T) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [hsplit] at hlogle
  have hlog2le : Real.log 2 ≤ Real.log (N * T) := by
    refine Real.log_le_log (by norm_num) ?_
    linarith
  linarith

theorem zeroGrowth_log_mid_arg {N d t T : ℝ} (hN1 : 1 ≤ N) (hT2 : 2 ≤ T)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) (htT : |t| ≤ T) :
    Real.log (d * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2)) ≤ 4 * Real.log (N * T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hx1 : (1 : ℝ) ≤ 3 * T := by linarith
  have hpow := pow_dyadicIndex_le hx1
  have hN0 : (0 : ℝ) < N := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have harg0 : (0 : ℝ) < d * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2) := by positivity
  have h7 : |t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2 ≤ 8 * T := by
    nlinarith [hpow, htT, abs_nonneg t]
  have hle : d * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2) ≤ 8 * (N * T) := by
    nlinarith [hdN, hdpos, hN0, h7]
  have hlogle := Real.log_le_log harg0 hle
  have hsplit : Real.log (8 * (N * T)) = Real.log 8 + Real.log (N * T) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [hsplit] at hlogle
  have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
  have hlogNT : Real.log 2 ≤ Real.log (N * T) := by
    refine Real.log_le_log (by norm_num) ?_
    linarith
  have hlog8 : Real.log 8 ≤ 3 * Real.log (N * T) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h8]
    linarith
  linarith

theorem zeroGrowth_log_far {N d t T : ℝ} (hN1 : 1 ≤ N) (hT2 : 2 ≤ T)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) (htT : |t| ≤ T) :
    (1 + Real.log (|t| + 4)) * (1 + Real.log (d * (|t| + 4)))
      ≤ 18 * (Real.log (N * T) * (1 + Real.log T)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have ht4 : |t| + 4 ≤ 3 * T := by nlinarith [htT, abs_nonneg t]
  have ht4pos : (0 : ℝ) < |t| + 4 := by positivity
  have hf1 : (1 + Real.log (|t| + 4)) ≤ 2 * (1 + Real.log T) := by
    have hlogle : Real.log (|t| + 4) ≤ Real.log (3 * T) :=
      Real.log_le_log ht4pos ht4
    have hsplit : Real.log (3 * T) = Real.log 3 + Real.log T := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    rw [hsplit] at hlogle
    have hlog3 : Real.log 3 ≤ 1 + Real.log T := by
      have hlog2le : Real.log 2 ≤ Real.log T := by
        refine Real.log_le_log (by norm_num) ?_
        linarith
      have hlog32 : Real.log 3 ≤ Real.log 2 + 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
        have hsplit : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num)]
        rw [hsplit] at h
        linarith
      linarith
    linarith
  have hf2 : (1 + Real.log (d * (|t| + 4))) ≤ 3 * (1 + Real.log (N * T)) := by
    have hle : d * (|t| + 4) ≤ 3 * (N * T) := by nlinarith [hdN, hN0, hdpos, ht4]
    have harg0 : (0 : ℝ) < d * (|t| + 4) := by positivity
    have hlogle := Real.log_le_log harg0 hle
    have hsplit : Real.log (3 * (N * T)) = Real.log 3 + Real.log (N * T) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    rw [hsplit] at hlogle
    have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
    have hlogNT : Real.log 2 ≤ Real.log (N * T) := by
      refine Real.log_le_log (by norm_num) ?_
      linarith
    have hlog3 : Real.log 3 ≤ 2 * (1 + Real.log (N * T)) := by
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hlogNT0 : (0 : ℝ) ≤ Real.log (N * T) := by
        exact Real.log_nonneg (by linarith)
      linarith
    linarith
  have hlogNT0 : (0 : ℝ) ≤ Real.log (N * T) := Real.log_nonneg (by nlinarith)
  have hlogT0 : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
  have harg1 : (1 : ℝ) ≤ d * (|t| + 4) := by
    have h4 : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
    have h4le : (4 : ℝ) ≤ d * (|t| + 4) := by
      have := mul_le_mul hd1 h4 (by norm_num) (le_of_lt hdpos)
      simpa using this
    linarith
  have hprod1 : (1 + Real.log (|t| + 4)) * (1 + Real.log (d * (|t| + 4)))
      ≤ 2 * (1 + Real.log T) * (3 * (1 + Real.log (N * T))) := by
    have h1 : (0 : ℝ) ≤ 1 + Real.log (d * (|t| + 4)) := by
      have hlog0 : (0 : ℝ) ≤ Real.log (d * (|t| + 4)) := Real.log_nonneg harg1
      linarith
    have h2 : (0 : ℝ) ≤ 2 * (1 + Real.log T) := by
      have hlog0 : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
      linarith
    exact mul_le_mul hf1 hf2 h1 h2
  have hprod2 : (1 + Real.log (N * T)) ≤ 3 * Real.log (N * T) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogNTge : (1 / 2 : ℝ) ≤ Real.log (N * T) := le_trans h2 (by
      have hNT2 : (2 : ℝ) ≤ N * T := by nlinarith
      exact Real.log_le_log (by norm_num) hNT2)
    linarith
  have hfinal : 2 * (1 + Real.log T) * (3 * (1 + Real.log (N * T)))
      ≤ 18 * (Real.log (N * T) * (1 + Real.log T)) := by
    have h1 : (1 + Real.log T) * (1 + Real.log (N * T))
        ≤ 3 * (Real.log (N * T) * (1 + Real.log T)) := by
      nlinarith [hprod2, hlogNT0, hlogT0]
    nlinarith [h1, hlogNT0, hlogT0]
  linarith

theorem zero_sum_growth_holds {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (Z : ZeroEnumeration χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C_I : ℝ, 0 ≤ C_I ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
        ‖Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
  obtain ⟨C1, hC10, hnear⟩ := sum_inv_one_add_abs_sub_le Z
  obtain ⟨C2, hC20, hfar⟩ := sum_far_le Z
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hd1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne χ.conductor)
  have hdN : (χ.conductor : ℝ) ≤ (N : ℝ) := by
    have hdvd : χ.conductor ∣ N := DirichletCharacter.conductor_dvd_level (χ := χ)
    have hNpos : 0 < N := NeZero.pos N
    exact_mod_cast Nat.le_of_dvd hNpos hdvd
  refine ⟨1, by norm_num, ?_⟩
  intro a b ha hab
  set K : ℝ := 4 * (a + 1) * (b + 2) / a with hKdef
  have hK0 : (0 : ℝ) ≤ K := by
    rw [hKdef]
    refine div_nonneg ?_ (le_of_lt ha)
    have h1 : (0 : ℝ) ≤ a + 1 := by linarith
    have h2 : (0 : ℝ) ≤ b + 2 := by linarith
    exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
  have hInn : (0 : ℝ) ≤ K * (C1 + C2 + 1) := by
    refine mul_nonneg hK0 ?_
    linarith [hC10, hC20]
  refine ⟨1024 * (K * (C1 + C2 + 1)), by positivity, ?_⟩
  intro σ hσ t
  set T : ℝ := |t| + 2 with hTdef
  have hT2 : 2 ≤ T := by rw [hTdef]; have := abs_nonneg t; linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have htT : |t| ≤ T := by rw [hTdef]; linarith [abs_nonneg t]
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hσa : a ≤ s.re := by rw [hsre]; exact hσ.1
  have hσb : s.re ≤ b := by rw [hsre]; exact hσ.2
  set term : ℤ → ℂ := fun n =>
    (s - (Z.γ n : ℂ) * Complex.I)⁻¹ - (((3 / 2 : ℂ) - (Z.γ n : ℂ) * Complex.I)⁻¹)
    with htermdef
  have hZeq : Zchi Z.γ s = ∑' n, term n := rfl
  have hpt : ∀ n : ℤ, ‖term n‖ ≤ K * (T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := by
    intro n
    have h := norm_Zchi_term_le (s := s) (γ := Z.γ n) ha hab hσa hσb
    rw [hsim] at h
    have h' : ‖term n‖ ≤ K * ((|t| + 2) /
        ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := by
      simpa [term, hKdef] using h
    simpa [hTdef] using h'
  set L : ℝ := Real.log ((N : ℝ) * T) * (1 + Real.log T) with hLdef
  have hlogNT0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * T) := by
    refine Real.log_nonneg ?_
    nlinarith [hN1, hT2]
  have hlogT0 : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
  have hL0 : (0 : ℝ) ≤ L := by rw [hLdef]; positivity
  have hdenpos : ∀ n : ℤ, (0 : ℝ) < 1 + |t - Z.γ n| := by
    intro n; positivity
  have hden2pos : ∀ n : ℤ, (0 : ℝ) < 1 + |Z.γ n| := by
    intro n; positivity
  -- the uniform finite-sum bound
  have hfin : ∀ S : Finset ℤ, (∑ n ∈ S, ‖term n‖) ≤ 1024 * (K * (C1 + C2)) * L := by
    intro S
    set P1 : ℤ → Prop := fun n => |Z.γ n| < T / 2
    set P3 : ℤ → Prop := fun n => 2 * T ≤ |Z.γ n|
    set S1 : Finset ℤ := S.filter P1 with hS1def
    set Sr : Finset ℤ := S.filter (fun n => ¬ P1 n) with hSrdef
    set S3 : Finset ℤ := Sr.filter P3 with hS3def
    set S2 : Finset ℤ := Sr.filter (fun n => ¬ P3 n) with hS2def
    have hpart1 : (∑ n ∈ S1, ‖term n‖) + (∑ n ∈ Sr, ‖term n‖) = ∑ n ∈ S, ‖term n‖ :=
      Finset.sum_filter_add_sum_filter_not S P1 (fun n => ‖term n‖)
    have hpart2 : (∑ n ∈ S3, ‖term n‖) + (∑ n ∈ S2, ‖term n‖) = ∑ n ∈ Sr, ‖term n‖ :=
      Finset.sum_filter_add_sum_filter_not Sr P3 (fun n => ‖term n‖)
    -- small region
    have h1 : (∑ n ∈ S1, ‖term n‖) ≤ 4 * K * ∑ n ∈ S1, (1 : ℝ) / (1 + |Z.γ n|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n hn => ?_)
      have hn1 : P1 n := (Finset.mem_filter.mp hn).2
      have hsmall : |Z.γ n| < (|t| + 2) / 2 := by simpa [P1, hTdef] using hn1
      have hfac : T ≤ 4 * (1 + |t - Z.γ n|) := by
        have := small_factor hsmall
        simpa [hTdef] using this
      have hstep : T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|)) ≤ 4 * (1 / (1 + |Z.γ n|)) := by
        rw [div_le_iff₀ (by positivity)]
        have hc : (1 / (1 + |Z.γ n|)) * ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))
            = 1 + |t - Z.γ n| := by
          field_simp
        calc T ≤ 4 * (1 + |t - Z.γ n|) := hfac
          _ = 4 * ((1 / (1 + |Z.γ n|)) * ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := by
              rw [hc]
          _ = 4 * (1 / (1 + |Z.γ n|)) * ((1 + |t - Z.γ n|) * (1 + |Z.γ n|)) := by ring
      calc ‖term n‖ ≤ K * (T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := hpt n
        _ ≤ K * (4 * (1 / (1 + |Z.γ n|))) := mul_le_mul_of_nonneg_left hstep hK0
        _ = 4 * K * (1 / (1 + |Z.γ n|)) := by ring
    have h1b : (∑ n ∈ S1, (1 : ℝ) / (1 + |Z.γ n|))
        ≤ C1 * ((dyadicIndex (T / 2) : ℝ) + 1) *
            Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2)) := by
      have hmem : ∀ n ∈ S1, |(0 : ℝ) - Z.γ n| < (2 : ℝ) ^ dyadicIndex (T / 2) := by
        intro n hn
        have hn1 : |Z.γ n| < T / 2 := (Finset.mem_filter.mp hn).2
        have hspec : T / 2 < (2 : ℝ) ^ dyadicIndex (T / 2) := dyadicIndex_spec (T / 2)
        have h0 : |(0 : ℝ) - Z.γ n| = |Z.γ n| := by rw [zero_sub, abs_neg]
        rw [h0]
        linarith
      have h := hnear 0 S1 (dyadicIndex (T / 2)) hmem
      simpa [abs_zero, sub_zero] using h
    -- middle region
    have h2 : (∑ n ∈ S2, ‖term n‖) ≤ 2 * K * ∑ n ∈ S2, (1 : ℝ) / (1 + |t - Z.γ n|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n hn => ?_)
      obtain ⟨hnr, hn3⟩ := Finset.mem_filter.mp hn
      have hn1 : ¬ P1 n := (Finset.mem_filter.mp hnr).2
      have hn1' : T / 2 ≤ |Z.γ n| := not_lt.mp (by simpa [P1] using hn1)
      have hmid : (|t| + 2) / 2 ≤ |Z.γ n| := by simpa [hTdef] using hn1'
      have hfac : T ≤ 2 * (1 + |Z.γ n|) := by
        have := mid_factor hmid
        simpa [hTdef] using this
      have hstep : T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|)) ≤ 2 * (1 / (1 + |t - Z.γ n|)) := by
        rw [div_le_iff₀ (by positivity)]
        have hc : (1 / (1 + |t - Z.γ n|)) * ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))
            = 1 + |Z.γ n| := by
          field_simp
        calc T ≤ 2 * (1 + |Z.γ n|) := hfac
          _ = 2 * ((1 / (1 + |t - Z.γ n|)) * ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := by
              rw [hc]
          _ = 2 * (1 / (1 + |t - Z.γ n|)) * ((1 + |t - Z.γ n|) * (1 + |Z.γ n|)) := by ring
      calc ‖term n‖ ≤ K * (T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := hpt n
        _ ≤ K * (2 * (1 / (1 + |t - Z.γ n|))) := mul_le_mul_of_nonneg_left hstep hK0
        _ = 2 * K * (1 / (1 + |t - Z.γ n|)) := by ring
    have h2b : (∑ n ∈ S2, (1 : ℝ) / (1 + |t - Z.γ n|))
        ≤ C1 * ((dyadicIndex (3 * T) : ℝ) + 1) *
            Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2)) := by
      have hmem : ∀ n ∈ S2, |t - Z.γ n| < (2 : ℝ) ^ dyadicIndex (3 * T) := by
        intro n hn
        obtain ⟨hnr, hn3⟩ := Finset.mem_filter.mp hn
        have hn1 : ¬ P1 n := (Finset.mem_filter.mp hnr).2
        have hn3' : ¬ P3 n := hn3
        have hn1' : T / 2 ≤ |Z.γ n| := not_lt.mp (by simpa [P1] using hn1)
        have hγ2 : |Z.γ n| < 2 * T := not_le.mp (by simpa [P3] using hn3')
        have hspec : 3 * T < (2 : ℝ) ^ dyadicIndex (3 * T) := dyadicIndex_spec (3 * T)
        have htri : |t - Z.γ n| ≤ |t| + |Z.γ n| := by
          have h := abs_add_le t (-Z.γ n)
          simpa [sub_eq_add_neg, abs_neg] using h
        linarith
      exact hnear t S2 (dyadicIndex (3 * T)) hmem
    -- far region
    have h3 : (∑ n ∈ S3, ‖term n‖) ≤ 2 * K * (∑ n ∈ S.filter P3, (T / (Z.γ n) ^ 2)) := by
      rw [Finset.mul_sum]
      have hsubset : S3 ⊆ S.filter P3 := by
        intro n hn
        obtain ⟨hnr, hn3⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnr).1, hn3⟩
      have hle : (∑ n ∈ S3, ‖term n‖) ≤ ∑ n ∈ S.filter P3, ‖term n‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
        intro n hn _
        exact norm_nonneg _
      refine le_trans hle ?_
      refine Finset.sum_le_sum (fun n hn => ?_)
      have hn3 : P3 n := (Finset.mem_filter.mp hn).2
      have hfar_h : 2 * (|t| + 2) ≤ |Z.γ n| := by simpa [P3, hTdef] using hn3
      have hγne : Z.γ n ≠ 0 := by
        intro h0
        have h2T : 2 * T ≤ (0 : ℝ) := by simpa [h0] using hfar_h
        linarith
      have hfac : T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|)) ≤ 2 * (T / (Z.γ n) ^ 2) := by
        have := far_factor (t := t) (γ := Z.γ n) hγne hfar_h
        simpa [hTdef] using this
      calc ‖term n‖ ≤ K * (T / ((1 + |t - Z.γ n|) * (1 + |Z.γ n|))) := hpt n
        _ ≤ K * (2 * (T / (Z.γ n) ^ 2)) := mul_le_mul_of_nonneg_left hfac hK0
        _ = 2 * K * (T / (Z.γ n) ^ 2) := by ring
    have h3b : (∑ n ∈ S.filter P3, (T / (Z.γ n) ^ 2))
        ≤ C2 * (1 + Real.log (|t| + 4)) * (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := by
      have h := hfar t (S.filter P3)
      have hfilter : (S.filter P3).filter (fun n => 2 * (|t| + 2) ≤ |Z.γ n|)
          = S.filter P3 := by
        ext n
        simp [Finset.mem_filter, P3, hTdef]
      rw [hfilter] at h
      simpa [P3, hTdef] using h
    -- log/dyadic bounds
    have hA : ((dyadicIndex (T / 2) : ℝ) + 1) ≤ 16 * (1 + Real.log (T / 2 + 2)) := by
      have hx : (1 : ℝ) ≤ T / 2 := by linarith
      exact dyadicIndex_le_log hx
    have hA2 : (1 + Real.log (T / 2 + 2)) ≤ 4 * (1 + Real.log T) := by
      have hargpos : (0 : ℝ) < T / 2 + 2 := by positivity
      have hle : T / 2 + 2 ≤ 2 * T := by linarith
      have hlogle : Real.log (T / 2 + 2) ≤ Real.log (2 * T) :=
        Real.log_le_log hargpos hle
      have hsplit : Real.log (2 * T) = Real.log 2 + Real.log T := by
        rw [Real.log_mul (by norm_num) (by linarith)]
      rw [hsplit] at hlogle
      have hlog2le : Real.log 2 ≤ 1 + Real.log T := by
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        linarith
      linarith
    have hA3 : ((dyadicIndex (T / 2) : ℝ) + 1) ≤ 64 * (1 + Real.log T) := by
      nlinarith [hA, hA2, hlogT0]
    have hB : ((dyadicIndex (3 * T) : ℝ) + 1) ≤ 16 * (1 + Real.log (3 * T + 2)) := by
      have hx : (1 : ℝ) ≤ 3 * T := by linarith
      exact dyadicIndex_le_log hx
    have hB2 : (1 + Real.log (3 * T + 2)) ≤ 4 * (1 + Real.log T) := by
      have hargpos : (0 : ℝ) < 3 * T + 2 := by positivity
      have hle : 3 * T + 2 ≤ 8 * T := by linarith
      have hlogle : Real.log (3 * T + 2) ≤ Real.log (8 * T) :=
        Real.log_le_log hargpos hle
      have hsplit : Real.log (8 * T) = Real.log 8 + Real.log T := by
        rw [Real.log_mul (by norm_num) (by linarith)]
      rw [hsplit] at hlogle
      have hlog8 : Real.log 8 ≤ 3 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        linarith
      linarith [hlogle, hlogT0]
    have hB3 : ((dyadicIndex (3 * T) : ℝ) + 1) ≤ 64 * (1 + Real.log T) := by
      nlinarith [hB, hB2, hlogT0]
    have hlog1 := zeroGrowth_log_small_arg (d := (χ.conductor : ℝ)) hN1 hT2 hd1 hdN
    have hlog2 := zeroGrowth_log_mid_arg (d := (χ.conductor : ℝ)) (t := t) hN1 hT2 hd1 hdN htT
    have hlog3 := zeroGrowth_log_far (d := (χ.conductor : ℝ)) (t := t) hN1 hT2 hd1 hdN htT
    have harg1pos : (0 : ℝ) ≤ Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2)) := by
      refine Real.log_nonneg ?_
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ dyadicIndex (T / 2) := one_le_pow₀ (by norm_num)
      nlinarith [hd1]
    have harg2pos : (0 : ℝ) ≤ Real.log ((χ.conductor : ℝ) *
        (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2)) := by
      refine Real.log_nonneg ?_
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ dyadicIndex (3 * T) := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ |t| := abs_nonneg t
      nlinarith [hd1]
    have hA4 : (0 : ℝ) ≤ 1 + Real.log T := by linarith
    have hprodA : ((dyadicIndex (T / 2) : ℝ) + 1) *
        Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2)) ≤ 128 * L := by
      have := mul_le_mul hA3 hlog1 harg1pos (by positivity : (0 : ℝ) ≤ 64 * (1 + Real.log T))
      rw [hLdef]
      calc ((dyadicIndex (T / 2) : ℝ) + 1) *
          Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2))
          ≤ 64 * (1 + Real.log T) * (2 * Real.log ((N : ℝ) * T)) := this
        _ = 128 * (Real.log ((N : ℝ) * T) * (1 + Real.log T)) := by ring
    have hprodB : ((dyadicIndex (3 * T) : ℝ) + 1) *
        Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2))
        ≤ 256 * L := by
      have := mul_le_mul hB3 hlog2 harg2pos (by positivity : (0 : ℝ) ≤ 64 * (1 + Real.log T))
      rw [hLdef]
      calc ((dyadicIndex (3 * T) : ℝ) + 1) *
          Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2))
          ≤ 64 * (1 + Real.log T) * (4 * Real.log ((N : ℝ) * T)) := this
        _ = 256 * (Real.log ((N : ℝ) * T) * (1 + Real.log T)) := by ring
    -- assemble the three regions
    have hS1 : (∑ n ∈ S1, ‖term n‖) ≤ 512 * K * C1 * L := by
      have h1' : (∑ n ∈ S1, ‖term n‖) ≤ 4 * K * (C1 * (128 * L)) := by
        calc (∑ n ∈ S1, ‖term n‖)
            ≤ 4 * K * ∑ n ∈ S1, (1 : ℝ) / (1 + |Z.γ n|) := h1
          _ ≤ 4 * K * (C1 * (128 * L)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (∑ n ∈ S1, (1 : ℝ) / (1 + |Z.γ n|))
                  ≤ C1 * (((dyadicIndex (T / 2) : ℝ) + 1) *
                      Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2))) := by
                    calc (∑ n ∈ S1, (1 : ℝ) / (1 + |Z.γ n|))
                        ≤ C1 * ((dyadicIndex (T / 2) : ℝ) + 1) *
                            Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2)) := h1b
                      _ = C1 * (((dyadicIndex (T / 2) : ℝ) + 1) *
                            Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ dyadicIndex (T / 2) + 2))) := by ring
                _ ≤ C1 * (128 * L) := mul_le_mul_of_nonneg_left hprodA hC10
      nlinarith [h1', hL0, hK0, hC10]
    have hS2 : (∑ n ∈ S2, ‖term n‖) ≤ 512 * K * C1 * L := by
      have h2' : (∑ n ∈ S2, ‖term n‖) ≤ 2 * K * (C1 * (256 * L)) := by
        calc (∑ n ∈ S2, ‖term n‖)
            ≤ 2 * K * ∑ n ∈ S2, (1 : ℝ) / (1 + |t - Z.γ n|) := h2
          _ ≤ 2 * K * (C1 * (256 * L)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (∑ n ∈ S2, (1 : ℝ) / (1 + |t - Z.γ n|))
                  ≤ C1 * (((dyadicIndex (3 * T) : ℝ) + 1) *
                      Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2))) := by
                    calc (∑ n ∈ S2, (1 : ℝ) / (1 + |t - Z.γ n|))
                        ≤ C1 * ((dyadicIndex (3 * T) : ℝ) + 1) *
                            Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2)) := h2b
                      _ = C1 * (((dyadicIndex (3 * T) : ℝ) + 1) *
                            Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ dyadicIndex (3 * T) + 2))) := by ring
                _ ≤ C1 * (256 * L) := mul_le_mul_of_nonneg_left hprodB hC10
      nlinarith [h2', hL0, hK0, hC10]
    have hS3 : (∑ n ∈ S3, ‖term n‖) ≤ 36 * K * C2 * L := by
      have h3' : (∑ n ∈ S3, ‖term n‖) ≤ 2 * K * (C2 * (18 * L)) := by
        calc (∑ n ∈ S3, ‖term n‖) ≤ 2 * K * (∑ n ∈ S.filter P3, (T / (Z.γ n) ^ 2)) := h3
          _ ≤ 2 * K * (C2 * (18 * L)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (∑ n ∈ S.filter P3, (T / (Z.γ n) ^ 2))
                  ≤ C2 * (1 + Real.log (|t| + 4)) *
                      (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := h3b
                _ = C2 * ((1 + Real.log (|t| + 4)) *
                      (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4)))) := by ring
                _ ≤ C2 * (18 * L) := mul_le_mul_of_nonneg_left hlog3 hC20
      nlinarith [h3', hL0, hK0, hC20]
    have hs : (∑ n ∈ S, ‖term n‖) = (∑ n ∈ S1, ‖term n‖)
        + ((∑ n ∈ S2, ‖term n‖) + (∑ n ∈ S3, ‖term n‖)) := by
      linarith [hpart1, hpart2]
    rw [hs]
    have hsum1 : (∑ n ∈ S1, ‖term n‖)
        + ((∑ n ∈ S2, ‖term n‖) + (∑ n ∈ S3, ‖term n‖))
        ≤ 512 * K * C1 * L + (512 * K * C1 * L + 36 * K * C2 * L) :=
      by linarith [hS1, hS2, hS3]
    have htarget : 512 * K * C1 * L + (512 * K * C1 * L + 36 * K * C2 * L)
        ≤ 1024 * K * (C1 + C2) * L := by
      have hm : (0 : ℝ) ≤ K * C2 * L := by
        refine mul_nonneg (mul_nonneg hK0 hC20) hL0
      have h1 : 36 * K * C2 * L ≤ 1024 * K * C2 * L := by nlinarith [hm]
      have hRHS : 1024 * K * (C1 + C2) * L
          = 1024 * K * C1 * L + 1024 * K * C2 * L := by ring
      rw [hRHS]
      linarith [h1]
    linarith [hsum1, htarget]
  -- summability and the tsum bound
  have hCI : ∀ S : Finset ℤ, (∑ n ∈ S, ‖term n‖) ≤ (1024 * (K * (C1 + C2 + 1))) * L := by
    intro S
    have hS := hfin S
    have h1 : 1024 * (K * (C1 + C2)) ≤ 1024 * (K * (C1 + C2 + 1)) := by nlinarith [hK0, hC10, hC20]
    have h2 : (1024 * (K * (C1 + C2))) * L ≤ (1024 * (K * (C1 + C2 + 1))) * L :=
      mul_le_mul_of_nonneg_right h1 hL0
    linarith [hS, h2]
  have hsumm : Summable (fun n : ℤ => ‖term n‖) :=
    summable_of_sum_le (fun n => norm_nonneg _) hCI
  have htsumle : (∑' n : ℤ, ‖term n‖) ≤ (1024 * (K * (C1 + C2 + 1))) * L :=
    Real.tsum_le_of_sum_le (fun n => norm_nonneg _) hCI
  calc ‖Zchi Z.γ s‖ = ‖∑' n, term n‖ := by rw [hZeq]
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ (1024 * (K * (C1 + C2 + 1))) * L := htsumle
    _ = (1024 * (K * (C1 + C2 + 1))) * Real.log ((N : ℝ) * (|t| + 2)) *
          (1 + Real.log (|t| + 2)) := by rw [hLdef, hTdef]; ring

theorem lemma34_residual_holds {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (Z : ZeroEnumeration χ) : Lemma34Residual χ Z :=
  ⟨zero_sum_growth_holds Z⟩

theorem gchi_growth {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {Z : ZeroEnumeration χ} (H : Lemma33Data χ Z) (hχodd : χ.Odd)
    (heuler : ∀ u : ℂ, (1 / 2 : ℝ) < u.re →
      logDeriv (fun x => DirichletCharacter.LFunction χ x) u
        = logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u
          + echi χ u)
    (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C_I : ℝ, 0 ≤ C_I ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
        ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
  gchi_growth_of_residual H hχodd heuler hN (lemma34_residual_holds Z)

end BandCollapse