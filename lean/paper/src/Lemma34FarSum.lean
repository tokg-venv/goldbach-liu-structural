import Mathlib
import Lemma34LocalCount
import Lemma34GeomWeighted
import Lemma34Shell

/-!
# Far-region weighted zero sum

For a finite set `S` of zeros with `|gamma| >= 2T`, `T = |t| + 2`,

  sum_{n in S, |gamma_n| >= 2T} T / gamma_n^2
    <= C (1 + log(|t|+4)) (1 + log(d (|t|+4))).

The zeros are grouped into dyadic shells `|gamma| ~ 2^j` with `j >= J0`, where
`2^J0 > 2T`.  Shell `j` has `O(2^j log(d 2^j))` points and weight `T 4^{-j}`, so each
contributes `O((1+log d)(j+3)2^{-j})`; the tail is geometric.
-/

namespace BandCollapse

open scoped BigOperators

theorem sum_far_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (Z : ZeroEnumeration χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (S : Finset ℤ),
      (∑ n ∈ S.filter (fun n => 2 * (|t| + 2) ≤ |Z.γ n|),
          (|t| + 2) / (Z.γ n) ^ 2)
        ≤ C * (1 + Real.log (|t| + 4)) *
            (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := by
  obtain ⟨C0, hC0, hcount⟩ := zeroCount_interval_le Z
  have hd1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne χ.conductor)
  refine ⟨2 ^ 20 * C0, by positivity, ?_⟩
  intro t S
  set T : ℝ := |t| + 2 with hTdef
  have hT2 : 2 ≤ T := by rw [hTdef]; have := abs_nonneg t; linarith
  set R : ℝ := 2 * T with hRdef
  have hR4 : 4 ≤ R := by rw [hRdef]; linarith
  set J0 : ℕ := dyadicIndex R with hJ0def
  have hJ0spec : R < (2 : ℝ) ^ J0 := dyadicIndex_spec R
  have hJ0spec' : 2 * T < (2 : ℝ) ^ J0 := by rw [← hRdef]; exact hJ0spec
  set F : Finset ℤ := S.filter (fun n => R ≤ |Z.γ n|) with hFdef
  set kfun : ℤ → ℕ := fun n => dyadicIndex |Z.γ n| with hkfundef
  set K : ℕ := F.sup kfun with hKdef
  have hJ0ge3 : 3 ≤ J0 := by
    by_contra hcon
    have hle : J0 ≤ 2 := by omega
    have hpowle : (2 : ℝ) ^ J0 ≤ 4 := by
      interval_cases J0 <;> norm_num
    linarith [hJ0spec, hR4, hpowle]
  have hk_ge : ∀ n ∈ F, J0 ≤ kfun n := by
    intro n hn
    rw [hFdef, Finset.mem_filter] at hn
    obtain ⟨hnS, hnR⟩ := hn
    by_contra hcon
    have hlt : kfun n < J0 := Nat.lt_of_not_le hcon
    have hmin : (2 : ℝ) ^ kfun n ≤ R := dyadicIndex_min R hlt
    have hspec : |Z.γ n| < (2 : ℝ) ^ kfun n := dyadicIndex_spec _
    linarith
  have hk_le_K : ∀ n ∈ F, kfun n ≤ K := by
    intro n hn
    rw [hKdef]
    exact Finset.le_sup (f := kfun) hn
  have hk_maps : (F : Set ℤ).MapsTo kfun
      ((Finset.range (K + 1)).filter (fun j => J0 ≤ j)) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hk_le_K n hn), hk_ge n hn⟩
  have hpoint : ∀ n ∈ F, T / (Z.γ n) ^ 2 ≤ 4 * T * (1 / 4 : ℝ) ^ (kfun n) := by
    intro n hn
    have hk1 : 1 ≤ kfun n := le_trans (by norm_num : (1:ℕ) ≤ 3) (le_trans hJ0ge3 (hk_ge n hn))
    have hmin : (2 : ℝ) ^ (kfun n - 1) ≤ |Z.γ n| :=
      dyadicIndex_min |Z.γ n| (by omega : kfun n - 1 < kfun n)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (kfun n - 1) := by positivity
    have hsq : (4 : ℝ) ^ (kfun n - 1) ≤ (Z.γ n) ^ 2 := by
      have hpow2 : ((2 : ℝ) ^ (kfun n - 1)) ^ 2 ≤ (Z.γ n) ^ 2 := by
        have h1 : ((2 : ℝ) ^ (kfun n - 1)) ^ 2 ≤ (|Z.γ n|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmin 2
        rwa [sq_abs] at h1
      have heq : (4 : ℝ) ^ (kfun n - 1) = ((2 : ℝ) ^ (kfun n - 1)) ^ 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      rw [heq]
      exact hpow2
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hdiv : T / (Z.γ n) ^ 2 ≤ T / (4 : ℝ) ^ (kfun n - 1) :=
      div_le_div_of_nonneg_left hT0 h4pos hsq
    have hpow4 : T / (4 : ℝ) ^ (kfun n - 1) = 4 * T * (1 / 4 : ℝ) ^ (kfun n) := by
      have hkS : kfun n = kfun n - 1 + 1 := by omega
      have h4a : (4 : ℝ) ^ (kfun n) = (4 : ℝ) ^ (kfun n - 1) * 4 := by
        conv_lhs => rw [hkS, pow_succ]
      have h1 : (1 / 4 : ℝ) ^ (kfun n) = 1 / ((4 : ℝ) ^ (kfun n)) := by
        rw [one_div, inv_pow, one_div]
      rw [h1, h4a]
      have ha : (4 : ℝ) ^ (kfun n - 1) ≠ 0 := by positivity
      field_simp
    linarith [hdiv, hpow4]
  have hshell : (∑ n ∈ F, T / (Z.γ n) ^ 2)
      ≤ ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
          ((F.filter (fun n => kfun n = j)).card : ℝ) * (4 * T * (1 / 4 : ℝ) ^ j) := by
    calc (∑ n ∈ F, T / (Z.γ n) ^ 2)
        ≤ ∑ n ∈ F, 4 * T * (1 / 4 : ℝ) ^ (kfun n) :=
          Finset.sum_le_sum hpoint
      _ = ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            ∑ n ∈ F.filter (fun n => kfun n = j), 4 * T * (1 / 4 : ℝ) ^ (kfun n) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (f := fun n => 4 * T * (1 / 4 : ℝ) ^ (kfun n)) hk_maps
      _ = ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            ((F.filter (fun n => kfun n = j)).card : ℝ) * (4 * T * (1 / 4 : ℝ) ^ j) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hconst : ∀ n ∈ F.filter (fun n => kfun n = j),
              4 * T * (1 / 4 : ℝ) ^ (kfun n) = 4 * T * (1 / 4 : ℝ) ^ j := by
            intro n hn
            rw [Finset.mem_filter] at hn
            rw [hn.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
      ((F.filter (fun n => kfun n = j)).card : ℝ)
        ≤ C0 * ((2 : ℝ) ^ (j + 1) + 2) *
            (Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3) := by
    intro j hj
    have h2j0 : (0 : ℝ) ≤ (2 : ℝ) ^ j := pow_nonneg (by norm_num) j
    have hmem : ∀ n ∈ F.filter (fun n => kfun n = j),
        -(2 : ℝ) ^ j ≤ Z.γ n ∧ Z.γ n ≤ (2 : ℝ) ^ j := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnF, hnj⟩ := hn
      have hspec : |Z.γ n| < (2 : ℝ) ^ j := by
        rw [← hnj]
        exact dyadicIndex_spec _
      have h1 := abs_lt.mp hspec
      constructor <;> linarith
    have hAB : -(2 : ℝ) ^ j ≤ (2 : ℝ) ^ j := by linarith
    have hbase := hcount (-(2 : ℝ) ^ j) ((2 : ℝ) ^ j) hAB
      (F.filter (fun n => kfun n = j)) hmem
    have hwidth : ((2 : ℝ) ^ j) - (-(2 : ℝ) ^ j) + 2 = (2 : ℝ) ^ (j + 1) + 2 := by
      rw [pow_succ]
      ring
    have hmax : max |-(2 : ℝ) ^ j| |(2 : ℝ) ^ j| = (2 : ℝ) ^ j := by
      rw [abs_neg, abs_of_nonneg h2j0]
      exact max_self _
    rw [hmax, hwidth] at hbase
    have hlog : Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ j + 2))
        ≤ Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3 := by
      have h2j1 : (2 : ℝ) ^ j + 2 ≤ 4 * ((2 : ℝ) ^ j) := by
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have harg : 0 < (χ.conductor : ℝ) * ((2 : ℝ) ^ j + 2) := by positivity
      have hle : Real.log ((χ.conductor : ℝ) * ((2 : ℝ) ^ j + 2))
          ≤ Real.log (4 * ((χ.conductor : ℝ) * (2 : ℝ) ^ j)) := by
        refine Real.log_le_log harg ?_
        nlinarith [hd1, h2j1, h2j0]
      have hsplit : Real.log (4 * ((χ.conductor : ℝ) * (2 : ℝ) ^ j))
          = Real.log 4 + Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
      have hlog4 : Real.log 4 ≤ (j : ℝ) + 3 := by
        have h4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have hlog2le : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            linarith
          push_cast
          linarith
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
        linarith
      linarith [hle, hsplit, hlog4]
    exact le_trans hbase (by
      have hlen : (0 : ℝ) ≤ C0 * ((2 : ℝ) ^ (j + 1) + 2) := by positivity
      exact mul_le_mul_of_nonneg_left hlog hlen)
  have hterm : ∀ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
      ((F.filter (fun n => kfun n = j)).card : ℝ) * (4 * T * (1 / 4 : ℝ) ^ j)
        ≤ 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
            (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j) := by
    intro j hj
    have hspec := hcard j hj
    have h2j1 : (0 : ℝ) ≤ (2 : ℝ) ^ j := pow_nonneg (by norm_num) j
    have hd0 : (0 : ℝ) ≤ Real.log (χ.conductor : ℝ) := Real.log_nonneg hd1
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
    have hA : (2 : ℝ) ^ (j + 1) + 2 ≤ 4 * (2 : ℝ) ^ j := by
      have h1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [h1]
      nlinarith
    have hB : Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3
        ≤ 2 * ((j : ℝ) + 3) * (1 + Real.log (χ.conductor : ℝ)) := by
      have hsplit : Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j)
          = Real.log (χ.conductor : ℝ) + (j : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog2le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      rw [hsplit]
      nlinarith [hlog2le, hj0, hd0]
    have hB0 : (0 : ℝ) ≤ Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3 := by
      have hlog0 : (0 : ℝ) ≤ Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) := by
        refine Real.log_nonneg ?_
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [hd1]
      linarith
    have hA0 : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ j := by positivity
    have hkey : ((2 : ℝ) ^ (j + 1) + 2) *
        (Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3)
        ≤ (4 * (2 : ℝ) ^ j) * (2 * ((j : ℝ) + 3) * (1 + Real.log (χ.conductor : ℝ))) :=
      mul_le_mul hA hB hB0 hA0
    have hcard' : ((F.filter (fun n => kfun n = j)).card : ℝ)
        ≤ C0 * ((4 * (2 : ℝ) ^ j) * (2 * ((j : ℝ) + 3) * (1 + Real.log (χ.conductor : ℝ)))) := by
      calc ((F.filter (fun n => kfun n = j)).card : ℝ)
          ≤ C0 * ((2 : ℝ) ^ (j + 1) + 2) *
              (Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3) := hspec
        _ = C0 * (((2 : ℝ) ^ (j + 1) + 2) *
              (Real.log ((χ.conductor : ℝ) * (2 : ℝ) ^ j) + (j : ℝ) + 3)) := by ring
        _ ≤ C0 * ((4 * (2 : ℝ) ^ j) *
              (2 * ((j : ℝ) + 3) * (1 + Real.log (χ.conductor : ℝ)))) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = C0 * ((4 * (2 : ℝ) ^ j) *
              (2 * ((j : ℝ) + 3) * (1 + Real.log (χ.conductor : ℝ)))) := by ring
    have hpow : (2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
      rw [← mul_pow]
      norm_num
    calc ((F.filter (fun n => kfun n = j)).card : ℝ) * (4 * T * (1 / 4 : ℝ) ^ j)
        ≤ (C0 * ((4 * (2 : ℝ) ^ j) *
              (2 * ((j : ℝ) + 3) * (1 + Real.log (χ.conductor : ℝ))))) *
            (4 * T * (1 / 4 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) * ((j : ℝ) + 3) *
            ((2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j) := by ring
      _ = 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
            (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j) := by
          rw [hpow]
          ring
  have hsum : (∑ n ∈ F, T / (Z.γ n) ^ 2)
      ≤ 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
          ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j) := by
    calc (∑ n ∈ F, T / (Z.γ n) ^ 2)
        ≤ ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            ((F.filter (fun n => kfun n = j)).card : ℝ) * (4 * T * (1 / 4 : ℝ) ^ j) :=
          hshell
      _ ≤ ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
              (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum hterm
      _ = 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
            ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
              (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j) := by
          rw [Finset.mul_sum]
  have hJ : ∀ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j), J0 ≤ j := by
    intro j hj
    rw [Finset.mem_filter] at hj
    exact hj.2
  have htail : (∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
      (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j))
      ≤ 4 * ((J0 : ℝ) + 3) * (1 / 2 : ℝ) ^ J0 := by
    have h1 := sum_succ_mul_pow_halves_tail_le J0
      ((Finset.range (K + 1)).filter (fun j => J0 ≤ j)) hJ
    have h2 := sum_pow_halves_tail_le J0
      ((Finset.range (K + 1)).filter (fun j => J0 ≤ j)) hJ
    have heq : (∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
        (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j))
        = (∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            (((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j))
          + (∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            2 * (1 / 2 : ℝ) ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => by ring)
    have h2' : (∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
        2 * (1 / 2 : ℝ) ^ j)
        = 2 * ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
    rw [heq, h2']
    have hsum2 : (∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
        ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j)
        + 2 * ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            (1 / 2 : ℝ) ^ j
        ≤ 2 * ((J0 : ℝ) + 3) * (1 / 2 : ℝ) ^ J0 + 2 * (2 * (1 / 2 : ℝ) ^ J0) := by
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hJ0' : (0 : ℝ) ≤ (J0 : ℝ) := by positivity
    have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J0 := by positivity
    nlinarith [hsum2, hJ0', hpow0]
  have hTpow : T * (1 / 2 : ℝ) ^ J0 ≤ 1 / 2 := by
    have h1 : T < (2 : ℝ) ^ J0 / 2 := by linarith [hJ0spec']
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ J0 := by positivity
    have h3 : T * (1 / 2 : ℝ) ^ J0 < ((2 : ℝ) ^ J0 / 2) * (1 / 2 : ℝ) ^ J0 :=
      mul_lt_mul_of_pos_right h1 h2
    have hmul : (2 : ℝ) ^ J0 * (1 / 2 : ℝ) ^ J0 = 1 := by
      rw [← mul_pow]
      norm_num
    have h4 : ((2 : ℝ) ^ J0 / 2) * (1 / 2 : ℝ) ^ J0 = 1 / 2 := by
      rw [div_mul_eq_mul_div, hmul]
    linarith [h3, h4]
  have hlog2ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hJ0log : ((J0 : ℝ) + 3) ≤ 64 * (1 + Real.log (|t| + 4)) := by
    have hmin : (2 : ℝ) ^ (J0 - 1) ≤ R := dyadicIndex_min R (by omega : J0 - 1 < J0)
    have hRle : R ≤ 2 * (|t| + 4) := by
      rw [hRdef, hTdef]
      have := abs_nonneg t
      linarith
    have hle : (2 : ℝ) ^ (J0 - 1) ≤ 2 * (|t| + 4) := le_trans hmin hRle
    have hlogle := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlogle
    have hcast : ((J0 - 1 : ℕ) : ℝ) = (J0 : ℝ) - 1 := by
      have h1 : 1 ≤ J0 := by omega
      push_cast [Nat.cast_sub h1]
      ring
    rw [hcast] at hlogle
    have hsplit : Real.log (2 * (|t| + 4)) = Real.log 2 + Real.log (|t| + 4) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    rw [hsplit] at hlogle
    have hT4 : (0 : ℝ) ≤ Real.log (|t| + 4) := by
      refine Real.log_nonneg ?_
      have := abs_nonneg t
      linarith
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hinv : ((J0 : ℝ) - 1) ≤ (Real.log 2 + Real.log (|t| + 4)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      linarith
    have hdiv : (Real.log 2 + Real.log (|t| + 4)) / Real.log 2
        = 1 + Real.log (|t| + 4) / Real.log 2 := by
      field_simp
    rw [hdiv] at hinv
    have hratio : Real.log (|t| + 4) / Real.log 2 ≤ 2 * Real.log (|t| + 4) := by
      rw [div_le_iff₀ hlog2pos]
      nlinarith [hlog2ge, hT4]
    linarith
  have hlogd : 1 + Real.log (χ.conductor : ℝ)
      ≤ 2 * (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := by
    have hdpos : (0 : ℝ) < (χ.conductor : ℝ) := by positivity
    have hT4pos : (0 : ℝ) < |t| + 4 := by positivity
    have hle : (χ.conductor : ℝ) ≤ (χ.conductor : ℝ) * (|t| + 4) := by
      have h1 : (1 : ℝ) ≤ |t| + 4 := by
        have := abs_nonneg t
        linarith
      nlinarith
    have hlog_le := Real.log_le_log hdpos hle
    have hsplit : Real.log ((χ.conductor : ℝ) * (|t| + 4))
        = Real.log (χ.conductor : ℝ) + Real.log (|t| + 4) := by
      rw [Real.log_mul (by positivity) (by positivity)]
    have hT4 : (0 : ℝ) ≤ Real.log (|t| + 4) := by
      refine Real.log_nonneg ?_
      have := abs_nonneg t
      linarith
    have hd0 : (0 : ℝ) ≤ Real.log (χ.conductor : ℝ) := Real.log_nonneg hd1
    rw [hsplit]
    linarith
  calc (∑ n ∈ F, T / (Z.γ n) ^ 2)
      ≤ 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
          ∑ j ∈ (Finset.range (K + 1)).filter (fun j => J0 ≤ j),
            (((j : ℝ) + 3) * (1 / 2 : ℝ) ^ j) := hsum
    _ ≤ 32 * C0 * T * (1 + Real.log (χ.conductor : ℝ)) *
          (4 * ((J0 : ℝ) + 3) * (1 / 2 : ℝ) ^ J0) := by
        refine mul_le_mul_of_nonneg_left htail ?_
        positivity
    _ = 128 * C0 * (1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3) *
          (T * (1 / 2 : ℝ) ^ J0) := by ring
    _ ≤ 128 * C0 * (1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3) * (1 / 2) := by
        have hfac : (0 : ℝ) ≤ 128 * C0 * (1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3) := by
          positivity
        exact mul_le_mul_of_nonneg_left hTpow hfac
    _ = 64 * C0 * (1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3) := by ring
    _ ≤ 2 ^ 20 * C0 * (1 + Real.log (|t| + 4)) *
          (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := by
        have hd0 : (0 : ℝ) ≤ Real.log (χ.conductor : ℝ) := Real.log_nonneg hd1
        have hT4 : (0 : ℝ) ≤ Real.log (|t| + 4) := by
          refine Real.log_nonneg ?_
          have := abs_nonneg t
          linarith
        have hlogd0 : (0 : ℝ) ≤ Real.log ((χ.conductor : ℝ) * (|t| + 4)) := by
          refine Real.log_nonneg ?_
          have h1 : (1 : ℝ) ≤ |t| + 4 := by
            have := abs_nonneg t
            linarith
          nlinarith [hd1]
        have h1 : (1 + Real.log (χ.conductor : ℝ))
            ≤ 2 * (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := hlogd
        have h2 : ((J0 : ℝ) + 3) ≤ 64 * (1 + Real.log (|t| + 4)) := hJ0log
        have ha : (0 : ℝ) ≤ 1 + Real.log (χ.conductor : ℝ) := by linarith
        have hb : (0 : ℝ) ≤ (J0 : ℝ) + 3 := by positivity
        have hc : (0 : ℝ) ≤ 1 + Real.log (|t| + 4) := by linarith
        have hd : (0 : ℝ) ≤ 1 + Real.log ((χ.conductor : ℝ) * (|t| + 4)) := by linarith
        have hmul1 : (1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3)
            ≤ (2 * (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))))
              * (64 * (1 + Real.log (|t| + 4))) := by
          exact mul_le_mul h1 h2 hb (by linarith [hd])
        have hC0' : (0 : ℝ) ≤ C0 := hC0
        have hbase : 64 * C0 * ((1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3))
            ≤ 64 * C0 * (128 * (1 + Real.log (|t| + 4)) *
                (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4)))) := by
          have hL : (0 : ℝ) ≤ 64 * C0 := by positivity
          have hmul1' : (1 + Real.log (χ.conductor : ℝ)) * ((J0 : ℝ) + 3)
              ≤ 128 * (1 + Real.log (|t| + 4)) *
                  (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := by
            nlinarith [hmul1]
          exact mul_le_mul_of_nonneg_left hmul1' hL
        have htarget : (0 : ℝ) ≤ C0 * (1 + Real.log (|t| + 4)) *
            (1 + Real.log ((χ.conductor : ℝ) * (|t| + 4))) := by
          refine mul_nonneg (mul_nonneg hC0' hc) hd
        nlinarith [hbase, htarget, hC0', ha, hb, hc, hd]

end BandCollapse