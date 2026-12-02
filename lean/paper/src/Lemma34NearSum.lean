import Mathlib
import Lemma34ShellSum
import Lemma34LocalCount

/-!
# Near-region weighted zero sum

For a finite set `S` of zeros with `|t - gamma_n| < 2^K`,

  sum_{n in S} 1/(1 + |t - gamma_n|) <= 32 C (K+1) log(d (|t| + 2^K + 2)),

where `C` is the local counting constant.  This is the near-region estimate in the
proof of (3.9).
-/

namespace BandCollapse

open scoped BigOperators

theorem sum_inv_one_add_abs_sub_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (Z : ZeroEnumeration χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (S : Finset ℤ) (K : ℕ),
      (∀ n ∈ S, |t - Z.γ n| < (2 : ℝ) ^ K) →
      (∑ n ∈ S, (1 : ℝ) / (1 + |t - Z.γ n|))
        ≤ C * ((K : ℝ) + 1) *
            Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ K + 2)) := by
  obtain ⟨C0, hC0, hcount⟩ := zeroCount_interval_le Z
  have hd1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne χ.conductor)
  refine ⟨32 * C0, by positivity, ?_⟩
  intro t S K hS
  set L : ℝ := Real.log ((χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ K + 2)) with hLdef
  have harg1 : (1 : ℝ) < (χ.conductor : ℝ) * (|t| + (2 : ℝ) ^ K + 2) := by
    have h2 : (1 : ℝ) < |t| + (2 : ℝ) ^ K + 2 := by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have ha := abs_nonneg t
      linarith
    nlinarith [hd1, h2]
  have hLpos : 0 < L := by
    rw [hLdef]
    exact Real.log_pos harg1
  have hL0 : 0 ≤ L := le_of_lt hLpos
  have hshell := sum_inv_one_add_le_shell S (fun n => |t - Z.γ n|) K
    (fun n _ => abs_nonneg _) hS
  have hcard : ∀ j ∈ Finset.range (K + 1),
      ((S.filter (fun n => |t - Z.γ n| < (2 : ℝ) ^ j)).card : ℝ)
        ≤ 2 * C0 * ((2 : ℝ) ^ (j + 1) + 2) * L := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjle : j ≤ K := Nat.le_of_lt_succ hj
    have htwoj0 : (0 : ℝ) ≤ (2 : ℝ) ^ j := pow_nonneg (by norm_num) j
    have hAB : t - (2 : ℝ) ^ j ≤ t + (2 : ℝ) ^ j := by linarith
    have hbase := hcount (t - (2 : ℝ) ^ j) (t + (2 : ℝ) ^ j) hAB
      (S.filter (fun n => |t - Z.γ n| < (2 : ℝ) ^ j)) (by
        intro n hn
        rw [Finset.mem_filter] at hn
        obtain ⟨hnS, hdn⟩ := hn
        have h1 : -(2 : ℝ) ^ j < t - Z.γ n := (abs_lt.mp hdn).1
        have h2 : t - Z.γ n < (2 : ℝ) ^ j := (abs_lt.mp hdn).2
        constructor <;> linarith)
    have habs1 : |t - (2 : ℝ) ^ j| ≤ |t| + (2 : ℝ) ^ j := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [le_abs_self t]
      · linarith [neg_abs_le t]
    have habs2 : |t + (2 : ℝ) ^ j| ≤ |t| + (2 : ℝ) ^ j := by
      calc |t + (2 : ℝ) ^ j| ≤ |t| + |(2 : ℝ) ^ j| := abs_add_le _ _
        _ = |t| + (2 : ℝ) ^ j := by rw [abs_of_nonneg htwoj0]
    have hmax : max |t - (2 : ℝ) ^ j| |t + (2 : ℝ) ^ j| ≤ |t| + (2 : ℝ) ^ K := by
      refine max_le ?_ ?_
      · refine le_trans habs1 ?_
        have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjle
        linarith
      · refine le_trans habs2 ?_
        have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjle
        linarith
    have hlogmono : Real.log ((χ.conductor : ℝ) *
        (max |t - (2 : ℝ) ^ j| |t + (2 : ℝ) ^ j| + 2)) ≤ L := by
      rw [hLdef]
      refine Real.log_le_log ?_ ?_
      · positivity
      · have h2 : max |t - (2 : ℝ) ^ j| |t + (2 : ℝ) ^ j| ≤ |t| + (2 : ℝ) ^ K := hmax
        nlinarith [hd1, h2]
    have hwidth : (t + (2 : ℝ) ^ j) - (t - (2 : ℝ) ^ j) + 2
        = (2 : ℝ) ^ (j + 1) + 2 := by
      rw [pow_succ]
      ring
    calc ((S.filter (fun n => |t - Z.γ n| < (2 : ℝ) ^ j)).card : ℝ)
        ≤ C0 * ((t + (2 : ℝ) ^ j) - (t - (2 : ℝ) ^ j) + 2) *
            Real.log ((χ.conductor : ℝ) *
              (max |t - (2 : ℝ) ^ j| |t + (2 : ℝ) ^ j| + 2)) := hbase
      _ = C0 * ((2 : ℝ) ^ (j + 1) + 2) *
            Real.log ((χ.conductor : ℝ) *
              (max |t - (2 : ℝ) ^ j| |t + (2 : ℝ) ^ j| + 2)) := by rw [hwidth]
      _ ≤ C0 * ((2 : ℝ) ^ (j + 1) + 2) * L := by
          have hw : (0 : ℝ) ≤ C0 * ((2 : ℝ) ^ (j + 1) + 2) := by positivity
          exact mul_le_mul_of_nonneg_left hlogmono hw
      _ ≤ 2 * C0 * ((2 : ℝ) ^ (j + 1) + 2) * L := by
          have hX : (0 : ℝ) ≤ C0 * ((2 : ℝ) ^ (j + 1) + 2) * L := by positivity
          linarith
  have hpow : ∀ j : ℕ, (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
    intro j
    rw [← mul_pow]
    norm_num
  have hterm : ∀ j ∈ Finset.range (K + 1),
      (2 * (1 / 2 : ℝ) ^ j) *
        ((S.filter (fun n => |t - Z.γ n| < (2 : ℝ) ^ j)).card : ℝ)
        ≤ 32 * C0 * L := by
    intro j hj
    have hspec := hcard j hj
    have hab : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := hpow j
    have ha0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    have hale : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hC0' : (0 : ℝ) ≤ C0 := hC0
    have hL0' : (0 : ℝ) ≤ L := hL0
    have hCL : (0 : ℝ) ≤ C0 * L := mul_nonneg hC0' hL0'
    have htwo : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]
      ring
    have hcross : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) = 2 := by
      rw [htwo]
      nlinarith [hab]
    have hb : (1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1) + 2) ≤ 4 := by
      rw [mul_add, hcross]
      nlinarith [ha0, hale]
    calc (2 * (1 / 2 : ℝ) ^ j) *
          ((S.filter (fun n => |t - Z.γ n| < (2 : ℝ) ^ j)).card : ℝ)
        ≤ (2 * (1 / 2 : ℝ) ^ j) * (2 * C0 * ((2 : ℝ) ^ (j + 1) + 2) * L) :=
          mul_le_mul_of_nonneg_left hspec (by positivity)
      _ = 4 * (C0 * L) * ((1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1) + 2)) := by ring
      _ ≤ 4 * (C0 * L) * 4 := by
          refine mul_le_mul_of_nonneg_left hb ?_
          positivity
      _ ≤ 32 * C0 * L := by
          nlinarith [hCL]
  calc (∑ n ∈ S, (1 : ℝ) / (1 + |t - Z.γ n|))
      ≤ ∑ j ∈ Finset.range (K + 1), (2 * (1 / 2 : ℝ) ^ j) *
          ((S.filter (fun n => |t - Z.γ n| < (2 : ℝ) ^ j)).card : ℝ) := hshell
    _ ≤ ∑ j ∈ Finset.range (K + 1), (32 * C0 * L) :=
        Finset.sum_le_sum hterm
    _ = ((K : ℝ) + 1) * (32 * C0 * L) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        push_cast
        ring
    _ = 32 * C0 * ((K : ℝ) + 1) * L := by ring

end BandCollapse