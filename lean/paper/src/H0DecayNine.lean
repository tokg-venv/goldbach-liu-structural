import H0Decay

namespace BandCollapse

open MeasureTheory
open Filter
open scoped Topology

variable {φ : ℝ → ℂ} {M₆ : ℝ}

/-!
# (7.9): polynomial decay of `Htilde0`

For the `C^6` model `PhiSix`, prove that `Htilde0 φ` decays like `|Im s|^{-6}` on any
compact subset of the half-plane `Re s > 0`.

The one-step identity `(s+k)·I_k = -I_{k+1}` (six times) gives the norm chain
`‖I_0‖ · |t|^6 ≤ ‖I_6‖`, and `‖I_6‖` is bounded by the sup of `H0C^(6)` times the length of
the support window `(0, 4/3]`.  This module contains the elementary inputs; the final
assembly is `norm_Htilde0_decay_six`.

In the application `φ` is the weight `φ(u) = u^{-1/2} Φ(u) = (√u)⁻¹ Φ(u)` of Li–Liu,
where `Φ` is smooth and compactly supported in `[1/3, 2/3]`; the `C^6` model hypotheses on
`φ` (derivatives supported in the window, derivative tower up to order 6, continuity,
bounded sixth derivative) are collected in `PhiSix`, which is exactly the C^6-level model
hypothesis required by (7.9).  `norm_Htilde0_decay_six_weight` below states the result
directly for that weight. -/

/-- The `k`-th partial Mellin integral of `H0C`: `I_k = ∫₀^∞ H0C^(k)(y) y^(s+k-1) dy`. -/
noncomputable def H0I (φ : ℝ → ℂ) (s : ℂ) (k : ℕ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), H0Deriv φ k y * (y : ℂ) ^ (s + (k : ℂ) - 1)

/-- The one-step integration by parts with the `k`-cast to `ℂ` made explicit. -/
theorem H0Decay_ibp_step_cast (h : PhiSix φ M₆) {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : k < 6) :
    (s + (k : ℂ)) * (∫ y in Set.Ioi (0 : ℝ), H0Deriv φ k y * (y : ℂ) ^ (s + (k : ℂ) - 1))
      = -∫ y in Set.Ioi (0 : ℝ), H0Deriv φ (k + 1) y * (y : ℂ) ^ (s + (k : ℂ)) := by
  have hkcast : ((((k : ℝ)) : ℂ)) = (k : ℂ) := by push_cast; ring
  simpa only [hkcast] using mellin_H0C_ibp_step h hs hk

/-- `I_{k+1}` written with exponent `s+k`. -/
theorem H0I_succ_eq (h : PhiSix φ M₆) {s : ℂ} (k : ℕ) :
    H0I φ s (k + 1) =
      ∫ y in Set.Ioi (0 : ℝ), H0Deriv φ (k + 1) y * (y : ℂ) ^ (s + (k : ℂ)) := by
  simp only [H0I]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  congr 2
  push_cast
  ring

/-- `I_0` is `Htilde0`. -/
theorem H0I_zero_eq (h : PhiSix φ M₆) {s : ℂ} : H0I φ s 0 = Htilde0 φ s := by
  have hfun : H0Deriv φ 0 = H0C φ := funext fun y =>
    (H0C_eq_H0Deriv_zero (PhiSix_supp_zero h) (PhiSix_continuous_zero h) y).symm
  have hexp : s + (0 : ℂ) - 1 = s - 1 := by ring
  simp only [H0I, hfun, Htilde0, mellin, smul_eq_mul, hexp]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  ring

/-- The one-step identity in terms of `H0I`. -/
theorem H0I_step (h : PhiSix φ M₆) {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : k < 6) :
    (s + (k : ℂ)) * H0I φ s k = -H0I φ s (k + 1) := by
  rw [H0I_succ_eq h k]
  exact H0Decay_ibp_step_cast h hs hk

/-- **A crude window bound.**  If `|H0C^(n)|` is bounded by `B` and `w.re ≤ c`, then the
Mellin-type integral of `H0C^(n)(y) y^w` over `(0, ∞)` is bounded by `B (4/3)^c (4/3)`. -/
theorem norm_Ioi_mul_cpow_supported_le {n : ℕ} {w : ℂ} {B c : ℝ}
    (h : PhiSix φ M₆) (hn : n ≤ 6) (hB : ∀ y, ‖H0Deriv φ n y‖ ≤ B) (hBnn : 0 ≤ B)
    (hw : 0 < w.re) (hwc : w.re ≤ c) :
    ‖∫ y in Set.Ioi (0 : ℝ), H0Deriv φ n y * (y : ℂ) ^ w‖ ≤ B * (4 / 3) ^ c * (4 / 3) := by
  have hconv : ∫ y in Set.Ioi (0 : ℝ), H0Deriv φ n y * (y : ℂ) ^ w
      = ∫ y in Set.Ioc (0 : ℝ) (4 / 3), H0Deriv φ n y * (y : ℂ) ^ w := by
    have hcongr : ∫ y in Set.Ioi (0 : ℝ), H0Deriv φ n y * (y : ℂ) ^ w
        = ∫ y in Set.Ioi (0 : ℝ),
            (Set.Ioc (0 : ℝ) (4 / 3)).indicator
              (fun y : ℝ => H0Deriv φ n y * (y : ℂ) ^ w) y := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      by_cases hmem : y ∈ Set.Ioc (0 : ℝ) (4 / 3)
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hy4 : (4 / 3 : ℝ) < y := by
          by_contra hle
          exact hmem ⟨hy, not_lt.mp hle⟩
        rw [PhiSix_H0Deriv_eq_zero_of_gt h hn hy4, zero_mul]
    rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (4 / 3) = Set.Ioc (0 : ℝ) (4 / 3) from by
      rw [Set.inter_eq_right]
      intro x hx
      exact hx.1]
  have hbound : ∀ y ∈ Set.uIoc (0 : ℝ) (4 / 3),
      ‖H0Deriv φ n y * (y : ℂ) ^ w‖ ≤ B * (4 / 3) ^ c := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 3)] at hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1 w]
    have hyw : y ^ w.re ≤ (4 / 3) ^ c := by
      calc y ^ w.re ≤ (4 / 3) ^ w.re :=
            Real.rpow_le_rpow hy.1.le hy.2 (le_of_lt hw)
        _ ≤ (4 / 3) ^ c := Real.rpow_le_rpow_of_exponent_le (by norm_num) hwc
    exact mul_le_mul (hB y) hyw (Real.rpow_nonneg hy.1.le _) hBnn
  rw [hconv, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const hbound) ?_
  norm_num

/-- Bound of `‖I_6‖`. -/
theorem H0I_bound_six (h : PhiSix φ M₆) {s : ℂ} {B b : ℝ} (hB : ∀ y, ‖H0Deriv φ 6 y‖ ≤ B)
    (hBnn : 0 ≤ B) (hs : 0 < s.re) (hsb : s.re ≤ b) :
    ‖H0I φ s 6‖ ≤ B * (4 / 3) ^ (b + 5) * (4 / 3) := by
  have hI6 : H0I φ s 6 = ∫ y in Set.Ioi (0 : ℝ), H0Deriv φ 6 y * (y : ℂ) ^ (s + (5 : ℂ)) :=
    H0I_succ_eq h 5
  rw [hI6]
  have hw5 : (s + (5 : ℂ)).re = s.re + 5 := by
    rw [Complex.add_re]
    norm_num
  refine norm_Ioi_mul_cpow_supported_le (n := 6) (w := s + (5 : ℂ)) (c := b + 5) h
    (by norm_num) hB hBnn ?_ ?_
  · rw [hw5]
    linarith
  · rw [hw5]
    linarith

/-- Bound of `‖I_1‖`. -/
theorem H0I_bound_one (h : PhiSix φ M₆) {s : ℂ} {B b : ℝ} (hB : ∀ y, ‖H0Deriv φ 1 y‖ ≤ B)
    (hBnn : 0 ≤ B) (hs : 0 < s.re) (hsb : s.re ≤ b) :
    ‖H0I φ s 1‖ ≤ B * (4 / 3) ^ b * (4 / 3) := by
  have hI1 : H0I φ s 1 = ∫ y in Set.Ioi (0 : ℝ), H0Deriv φ 1 y * (y : ℂ) ^ s := by
    rw [H0I_succ_eq h 0]
    congr 1
    congr 1
    simp
  rw [hI1]
  exact norm_Ioi_mul_cpow_supported_le (n := 1) (w := s) (c := b) h (by norm_num) hB hBnn hs hsb

/-- Norm chain step: `‖I_k‖ |t| ≤ ‖I_{k+1}‖`, where `t = Im s`. -/
theorem H0I_norm_step (h : PhiSix φ M₆) {s : ℂ} (hs : 0 < s.re) {t : ℝ} (hst : s.im = t)
    {k : ℕ} (hk : k < 6) :
    ‖H0I φ s k‖ * |t| ≤ ‖H0I φ s (k + 1)‖ := by
  have hstep := H0I_step h hs hk
  have hnorm : ‖s + (k : ℂ)‖ * ‖H0I φ s k‖ = ‖H0I φ s (k + 1)‖ := by
    have hIk : -((s + (k : ℂ)) * H0I φ s k) = H0I φ s (k + 1) := by
      have := congrArg Neg.neg hstep
      simpa using this
    calc ‖s + (k : ℂ)‖ * ‖H0I φ s k‖ = ‖(s + (k : ℂ)) * H0I φ s k‖ := by rw [norm_mul]
      _ = ‖-((s + (k : ℂ)) * H0I φ s k)‖ := by rw [norm_neg]
      _ = ‖H0I φ s (k + 1)‖ := by rw [hIk]
  have him : (s + (k : ℂ)).im = t := by
    rw [Complex.add_im]
    simpa using hst
  have htle : |t| ≤ ‖s + (k : ℂ)‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm _
  calc ‖H0I φ s k‖ * |t| ≤ ‖H0I φ s k‖ * ‖s + (k : ℂ)‖ :=
        mul_le_mul_of_nonneg_left htle (norm_nonneg _)
    _ = ‖H0I φ s (k + 1)‖ := by rw [mul_comm, hnorm]

/-- Six norm inequalities multiply to `‖I_0‖ |t|^6 ≤ ‖I_6‖`. -/
theorem H0I_norm_chain (h : PhiSix φ M₆) {s : ℂ} (hs : 0 < s.re) {t : ℝ} (hst : s.im = t) :
    ‖H0I φ s 0‖ * |t| ^ 6 ≤ ‖H0I φ s 6‖ := by
  have ht0 : (0 : ℝ) ≤ |t| := abs_nonneg t
  have h1 := H0I_norm_step h hs hst (k := 0) (by norm_num)
  have h2 := H0I_norm_step h hs hst (k := 1) (by norm_num)
  have h3 := H0I_norm_step h hs hst (k := 2) (by norm_num)
  have h4 := H0I_norm_step h hs hst (k := 3) (by norm_num)
  have h5 := H0I_norm_step h hs hst (k := 4) (by norm_num)
  have h6 := H0I_norm_step h hs hst (k := 5) (by norm_num)
  have e2 : ‖H0I φ s 0‖ * |t| ^ 2 ≤ ‖H0I φ s 2‖ := by
    have h12 : ‖H0I φ s 0‖ * |t| ^ 2 ≤ ‖H0I φ s 1‖ * |t| := by
      have := mul_le_mul_of_nonneg_right h1 ht0
      simpa [pow_two, mul_assoc] using this
    exact le_trans h12 h2
  have e3 : ‖H0I φ s 0‖ * |t| ^ 3 ≤ ‖H0I φ s 3‖ := by
    have h23 : ‖H0I φ s 0‖ * |t| ^ 3 ≤ ‖H0I φ s 2‖ * |t| := by
      have := mul_le_mul_of_nonneg_right e2 ht0
      calc ‖H0I φ s 0‖ * |t| ^ 3 = (‖H0I φ s 0‖ * |t| ^ 2) * |t| := by ring
        _ ≤ ‖H0I φ s 2‖ * |t| := this
    exact le_trans h23 h3
  have e4 : ‖H0I φ s 0‖ * |t| ^ 4 ≤ ‖H0I φ s 4‖ := by
    have h34 : ‖H0I φ s 0‖ * |t| ^ 4 ≤ ‖H0I φ s 3‖ * |t| := by
      have := mul_le_mul_of_nonneg_right e3 ht0
      calc ‖H0I φ s 0‖ * |t| ^ 4 = (‖H0I φ s 0‖ * |t| ^ 3) * |t| := by ring
        _ ≤ ‖H0I φ s 3‖ * |t| := this
    exact le_trans h34 h4
  have e5 : ‖H0I φ s 0‖ * |t| ^ 5 ≤ ‖H0I φ s 5‖ := by
    have h45 : ‖H0I φ s 0‖ * |t| ^ 5 ≤ ‖H0I φ s 4‖ * |t| := by
      have := mul_le_mul_of_nonneg_right e4 ht0
      calc ‖H0I φ s 0‖ * |t| ^ 5 = (‖H0I φ s 0‖ * |t| ^ 4) * |t| := by ring
        _ ≤ ‖H0I φ s 4‖ * |t| := this
    exact le_trans h45 h5
  have h56 : ‖H0I φ s 0‖ * |t| ^ 6 ≤ ‖H0I φ s 5‖ * |t| := by
    have := mul_le_mul_of_nonneg_right e5 ht0
    calc ‖H0I φ s 0‖ * |t| ^ 6 = (‖H0I φ s 0‖ * |t| ^ 5) * |t| := by ring
      _ ≤ ‖H0I φ s 5‖ * |t| := this
  exact le_trans h56 h6

/-- Bound of `‖I_0‖` using one integration by parts and `‖s‖ ≥ a`. -/
theorem H0I_bound_zero (h : PhiSix φ M₆) {s : ℂ} {B a b : ℝ}
    (hB : ∀ y, ‖H0Deriv φ 1 y‖ ≤ B) (hBnn : 0 ≤ B) (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 < s.re) (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖H0I φ s 0‖ ≤ (B * (4 / 3) ^ b * (4 / 3)) / a := by
  have hstep := H0I_step h hs (k := 0) (by norm_num)
  have hstep' : s * H0I φ s 0 = -H0I φ s 1 := by simpa using hstep
  have hnorm : ‖s‖ * ‖H0I φ s 0‖ = ‖H0I φ s 1‖ := by
    have hIk : -(s * H0I φ s 0) = H0I φ s 1 := by
      have := congrArg Neg.neg hstep'
      simpa using this
    calc ‖s‖ * ‖H0I φ s 0‖ = ‖s * H0I φ s 0‖ := by rw [norm_mul]
      _ = ‖-(s * H0I φ s 0)‖ := by rw [norm_neg]
      _ = ‖H0I φ s 1‖ := by rw [hIk]
  have hI1 : ‖H0I φ s 1‖ ≤ B * (4 / 3) ^ b * (4 / 3) := H0I_bound_one h hB hBnn hs hsb
  have hsge : a ≤ ‖s‖ := by
    calc a ≤ s.re := hsa
      _ ≤ ‖s‖ := Complex.re_le_norm s
  have hgoal : ‖H0I φ s 0‖ * a ≤ B * (4 / 3) ^ b * (4 / 3) := by
    calc ‖H0I φ s 0‖ * a ≤ ‖H0I φ s 0‖ * ‖s‖ :=
          mul_le_mul_of_nonneg_left hsge (norm_nonneg _)
      _ = ‖H0I φ s 1‖ := by rw [mul_comm, hnorm]
      _ ≤ B * (4 / 3) ^ b * (4 / 3) := hI1
  rw [le_div_iff₀ ha]
  exact hgoal

/-- **(7.9).**  On a compact interval `[a, b] ⊂ (0, ∞)` the Mellin transform `Htilde0 φ`
decays at least like `|Im s|^{-6}`, uniformly in `Re s ∈ [a, b]`. -/
theorem norm_Htilde0_decay_six (h : PhiSix φ M₆) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6 := by
  obtain ⟨B6, hB6⟩ := PhiSix_H0Deriv_bound h (k := 6) (by norm_num)
  obtain ⟨B1, hB1⟩ := PhiSix_H0Deriv_bound h (k := 1) (by norm_num)
  set B6' : ℝ := max B6 0
  set B1' : ℝ := max B1 0
  have hB6' : ∀ y, ‖H0Deriv φ 6 y‖ ≤ B6' := fun y => le_trans (hB6 y) (le_max_left _ _)
  have hB6nn : 0 ≤ B6' := le_max_right _ _
  have hB1' : ∀ y, ‖H0Deriv φ 1 y‖ ≤ B1' := fun y => le_trans (hB1 y) (le_max_left _ _)
  have hB1nn : 0 ≤ B1' := le_max_right _ _
  set C1 : ℝ := B6' * (4 / 3) ^ (b + 5) * (4 / 3)
  set C2 : ℝ := B1' * (4 / 3) ^ b * (4 / 3)
  have hC1nn : 0 ≤ C1 := by positivity
  have hC2nn : 0 ≤ C2 := by positivity
  refine ⟨64 * max (C2 / a) C1 + 1, by positivity, ?_⟩
  intro σ hσ t
  have hσa : a ≤ σ := hσ.1
  have hσb : σ ≤ b := hσ.2
  have hσpos : 0 < σ := lt_of_lt_of_le ha hσa
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hs_re : s.re = σ := by
    simp only [hs_def]
    simp [Complex.add_re, Complex.mul_re]
  have hs_im : s.im = t := by
    simp only [hs_def]
    simp [Complex.add_im, Complex.mul_im]
  have hs : 0 < s.re := by rw [hs_re]; exact hσpos
  have hsa : a ≤ s.re := by rw [hs_re]; exact hσa
  have hsb : s.re ≤ b := by rw [hs_re]; exact hσb
  have hI6le : ‖H0I φ s 6‖ ≤ C1 := H0I_bound_six h hB6' hB6nn hs hsb
  have hI1le : ‖H0I φ s 1‖ ≤ C2 := H0I_bound_one h hB1' hB1nn hs hsb
  have hI0le : ‖H0I φ s 0‖ ≤ C2 / a := H0I_bound_zero h hB1' hB1nn ha hab hs hsa hsb
  have hchain := H0I_norm_chain h hs hs_im (t := t)
  have hmain : ‖H0I φ s 0‖ ≤ (64 * max (C2 / a) C1 + 1) / (1 + |t|) ^ 6 := by
    rcases eq_or_ne t 0 with ht | ht
    · subst ht
      have h2 : C2 / a ≤ 64 * max (C2 / a) C1 + 1 := by
        have h3 : C2 / a ≤ max (C2 / a) C1 := le_max_left _ _
        have hnn : 0 ≤ max (C2 / a) C1 := le_trans (div_nonneg hC2nn ha.le) h3
        nlinarith
      simpa using le_trans hI0le h2
    · have htabs : 0 < |t| := abs_pos.mpr ht
      by_cases hge : (1 : ℝ) ≤ |t|
      · have h1 : ‖H0I φ s 0‖ ≤ C1 / |t| ^ 6 := by
          have h : ‖H0I φ s 0‖ * |t| ^ 6 ≤ C1 := le_trans hchain hI6le
          rw [le_div_iff₀ (pow_pos htabs 6)]
          exact h
        have hpow : (1 + |t|) ^ 6 ≤ 64 * |t| ^ 6 := by
          have h2t : 1 + |t| ≤ 2 * |t| := by nlinarith
          calc (1 + |t|) ^ 6 ≤ (2 * |t|) ^ 6 := pow_le_pow_left₀ (by positivity) h2t 6
            _ = 64 * |t| ^ 6 := by ring
        refine (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ 6)).mpr ?_
        calc ‖H0I φ s 0‖ * (1 + |t|) ^ 6
            ≤ ‖H0I φ s 0‖ * (64 * |t| ^ 6) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = 64 * (‖H0I φ s 0‖ * |t| ^ 6) := by ring
          _ ≤ 64 * C1 := mul_le_mul_of_nonneg_left (le_trans hchain hI6le) (by norm_num)
          _ ≤ 64 * max (C2 / a) C1 + 1 := by
              nlinarith [le_max_right (C2 / a) C1]
      · have hlt : |t| < 1 := not_le.mp hge
        have hden_le : (1 + |t|) ^ 6 ≤ 64 := by
          have h1t : 1 + |t| ≤ 2 := by nlinarith
          calc (1 + |t|) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) h1t 6
            _ = 64 := by norm_num
        refine (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ 6)).mpr ?_
        have h4 : ‖H0I φ s 0‖ * (1 + |t|) ^ 6 ≤ (C2 / a) * 64 :=
          mul_le_mul hI0le hden_le (by positivity) (by positivity)
        have h5 : (C2 / a) * 64 ≤ 64 * max (C2 / a) C1 + 1 := by
          nlinarith [le_max_left (C2 / a) C1]
        exact le_trans h4 h5
  rw [← H0I_zero_eq h]
  exact hmain

/-- **(7.9) with the paper's weight.**  For the weight `φ(u) = u^{-1/2} Φ(u) = (√u)⁻¹ Φ(u)`
satisfying the `C^6` model hypotheses (`PhiSix`), `Htilde0 φ` decays like `|Im s|^{-6}` on
compact subsets of `Re s > 0`. -/
theorem norm_Htilde0_decay_six_weight (Φ : ℝ → ℂ) (M₆ : ℝ)
    (h : PhiSix (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) M₆)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Htilde0 (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6 :=
  norm_Htilde0_decay_six h ha hab

end BandCollapse