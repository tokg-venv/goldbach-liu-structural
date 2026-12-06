import KAppendix
import H0Seven12Full
import ContourIntegrable

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory
open scoped BigOperators Topology

namespace BandCollapse

/-! ## A uniform bound for the continued K-block kernel -/

theorem norm_Kminus_uniform_two {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ‖Kminus (onLine α t) (onLine β u)‖ ≤ C := by
  let B1 : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - α - 1) * (1 - x) ^ ((α + β) - 1)
  let B2 : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - β - 1) * (1 - x) ^ ((α + β) - 1)
  let B3 : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - α - 1) * (1 - x) ^ (1 / 2 - β - 1)
  refine ⟨max (B1 + B2 + B3) 0, le_max_right _ _, fun t u => ?_⟩
  have h1 : ((1 / 2 : ℂ) - onLine α t).re = 1 / 2 - α := by simp [onLine]
  have h2 : ((1 / 2 : ℂ) - onLine β u).re = 1 / 2 - β := by simp [onLine]
  have h3 : (onLine α t + onLine β u).re = α + β := by simp [onLine]
  have hp1 : 0 < ((1 / 2 : ℂ) - onLine α t).re := by rw [h1]; linarith
  have hp2 : 0 < ((1 / 2 : ℂ) - onLine β u).re := by rw [h2]; linarith
  have hp3 : 0 < (onLine α t + onLine β u).re := by rw [h3]; linarith
  have b1 := norm_Beta_le (s := (1 / 2 : ℂ) - onLine α t) (t := onLine α t + onLine β u) hp1 hp3
  have b2 := norm_Beta_le (s := (1 / 2 : ℂ) - onLine β u) (t := onLine α t + onLine β u) hp2 hp3
  have b3 := norm_Beta_le (s := (1 / 2 : ℂ) - onLine α t) (t := (1 / 2 : ℂ) - onLine β u) hp1 hp2
  rw [h1, h3] at b1
  rw [h2, h3] at b2
  rw [h1, h2] at b3
  unfold Kminus
  have ht1 := norm_sub_le
    (Beta (1 / 2 - onLine α t) (onLine α t + onLine β u) +
      Beta (1 / 2 - onLine β u) (onLine α t + onLine β u))
    (Beta (1 / 2 - onLine α t) (1 / 2 - onLine β u))
  have ht2 := norm_add_le
    (Beta (1 / 2 - onLine α t) (onLine α t + onLine β u))
    (Beta (1 / 2 - onLine β u) (onLine α t + onLine β u))
  exact le_trans (by linarith [ht1, ht2, b1, b2, b3]) (le_max_left _ _)

theorem norm_KminusG_uniform_two {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ‖KminusG (onLine α t) (onLine β u)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := norm_Kminus_uniform_two hα0 hβ0 hα2 hβ2
  refine ⟨C, hC, fun t u => ?_⟩
  rw [KminusG_eq_Kminus]
  · exact hbound t u
  · simpa [onLine] using hα0
  · simpa [onLine] using hβ0
  · simpa [onLine] using hα2
  · simpa [onLine] using hβ2

theorem norm_SNc_analytic_line_le (N : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖SNc N ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C * (1 + |v|) := by
  obtain ⟨C, hC, hbound⟩ := norm_SN_analytic_line_le N ha0 ha1
  exact ⟨C, hC, fun v => by simpa [SNc] using hbound v⟩

theorem one_add_abs_le_two_norm_one_add_onLine {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    1 + |t| ≤ 2 * ‖(1 : ℂ) + onLine σ t‖ := by
  have hre : ((1 : ℂ) + onLine σ t).re = 1 + σ := by simp [onLine]
  have him : ((1 : ℂ) + onLine σ t).im = t := by simp [onLine]
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + onLine σ t‖ := by
    have h := Complex.abs_re_le_norm ((1 : ℂ) + onLine σ t)
    rw [hre] at h
    have hpos : (0 : ℝ) < 1 + σ := by linarith
    rw [abs_of_pos hpos] at h
    linarith
  have h2 : |t| ≤ ‖(1 : ℂ) + onLine σ t‖ := by
    have h := Complex.abs_im_le_norm ((1 : ℂ) + onLine σ t)
    simpa [him] using h
  have hmax : (1 + |t|) / 2 ≤ max (1 : ℝ) |t| := by
    rcases le_total (1 : ℝ) |t| with h | h
    · rw [max_eq_right h]; nlinarith [abs_nonneg t]
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have hge : max (1 : ℝ) |t| ≤ ‖(1 : ℂ) + onLine σ t‖ := max_le h1 h2
  linarith

theorem norm_KkernelC_uniform {N : ℕ} [NeZero N] {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ‖KkernelC N (onLine α t) (onLine β u)‖ ≤ C := by
  obtain ⟨CK, hCK, hK⟩ := norm_KminusG_uniform_two hα0 hβ0 hα2 hβ2
  obtain ⟨CS, hCS, hS⟩ := norm_SNc_analytic_line_le N (a := α + β) (by linarith) (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let Cn : ℝ := (N : ℝ) ^ (-(α + β))
  refine ⟨4 * Cn * CS * CK, by positivity, fun t u => ?_⟩
  set s := onLine α t
  set z := onLine β u
  set w := s + starRingEnd ℂ z
  have hwre : w.re = α + β := by simp [w, s, z, onLine]
  have hwim : w.im = t - u := by simp [w, s, z, onLine]; ring
  have hw : w = ((α + β : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hwre, hwim]
  have hNnorm : ‖(N : ℂ) ^ (-w)‖ = Cn := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_num]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos (-w)]
    simp [Cn, hwre]
  have hSN : ‖SNc N w‖ ≤ CS * (1 + |t - u|) := by
    have h := hS (t - u)
    simpa [hw] using h
  have hKG : ‖KminusG s (starRingEnd ℂ z)‖ ≤ CK := by
    have h := hK t (-u)
    simpa [s, z, onLine] using h
  have hden1 : 1 + |t| ≤ 2 * ‖(1 : ℂ) + s‖ := by
    simpa [s] using one_add_abs_le_two_norm_one_add_onLine hα0 t
  have hden2 : 1 + |u| ≤ 2 * ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
    have h := one_add_abs_le_two_norm_one_add_onLine hβ0 u
    have hconj : (1 : ℂ) + starRingEnd ℂ z = starRingEnd ℂ ((1 : ℂ) + z) := by simp
    rw [hconj, RCLike.norm_conj]
    simpa [z] using h
  have hdenpos : 0 < ‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
    have h1 : (0 : ℝ) < ‖(1 : ℂ) + s‖ := by
      have hpos : (0 : ℝ) < 1 + |t| := by positivity
      linarith
    have h2 : (0 : ℝ) < ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
      have hpos : (0 : ℝ) < 1 + |u| := by positivity
      linarith
    positivity
  have hnum : ‖(N : ℂ) ^ (-w) * SNc N w * KminusG s (starRingEnd ℂ z)‖
      ≤ Cn * (CS * (1 + |t - u|)) * CK := by
    rw [norm_mul, norm_mul, hNnorm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSN (by positivity)) hKG (norm_nonneg _) (by positivity)
  have hden : ((1 + |t|) * (1 + |u|)) / 4
      ≤ ‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖ := by
    have hmul : (1 + |t|) * (1 + |u|)
        ≤ (2 * ‖(1 : ℂ) + s‖) * (2 * ‖(1 : ℂ) + starRingEnd ℂ z‖) :=
      mul_le_mul hden1 hden2 (by positivity) (by positivity)
    nlinarith
  have hineq : 1 + |t - u| ≤ (1 + |t|) * (1 + |u|) := by
    have h : |t - u| ≤ |t| + |u| := by
      calc |t - u| = |t + (-u)| := by congr 1
        _ ≤ |t| + |-u| := abs_add_le _ _
        _ = |t| + |u| := by simp
    nlinarith [abs_nonneg t, abs_nonneg u]
  have hdenlower : 1 + |t - u| ≤ 4 * (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖) := by
    calc
      1 + |t - u| ≤ (1 + |t|) * (1 + |u|) := hineq
      _ ≤ 4 * (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖) := by nlinarith
  calc
    ‖KkernelC N (onLine α t) (onLine β u)‖
        = ‖-((N : ℂ) ^ (-w) * SNc N w * KminusG s (starRingEnd ℂ z))
            / ((1 + s) * (1 + starRingEnd ℂ z))‖ := by
              simp [KkernelC, KNc, s, z, w]
    _ = ‖(N : ℂ) ^ (-w) * SNc N w * KminusG s (starRingEnd ℂ z)‖
          / ‖(1 + s) * (1 + starRingEnd ℂ z)‖ := by
      rw [neg_div, norm_neg, norm_div]
    _ ≤ (Cn * (CS * (1 + |t - u|)) * CK)
          / (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖) := by
      gcongr
      rw [norm_mul]
    _ = Cn * CS * CK * ((1 + |t - u|)
          / (‖(1 : ℂ) + s‖ * ‖(1 : ℂ) + starRingEnd ℂ z‖)) := by
      field_simp [ne_of_gt hdenpos]
    _ ≤ Cn * CS * CK * 4 := by
      gcongr
      rw [div_le_iff₀ hdenpos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdenlower
    _ = 4 * Cn * CS * CK := by ring

end BandCollapse
