import H0Smooth

namespace BandCollapse

open MeasureTheory

/-!
# A C⁶ model function and the derivative tower of `H0C`

`PhiSix` bundles the C⁶ hypotheses on the model function `φ` (support in `(1/3, 2/3)`
for every derivative up to order six, derivative chain, continuity, and a bound on the sixth
derivative).  Under these hypotheses `H0C` has six derivatives, each of which is supported in
`[-1/3, 4/3]` and uniformly bounded; this is the input for the six integrations by parts in
(7.9).
-/

/-- **C⁶ model hypotheses** on `φ`: every derivative up to order six is supported in
`(1/3, 2/3)`, the derivative chain holds to order six, the derivatives are continuous, and the
sixth derivative is bounded. -/
structure PhiSix (φ : ℝ → ℂ) (M₆ : ℝ) : Prop where
  hsupp : ∀ n : ℕ, n ≤ 6 → ∀ x : ℝ, (deriv^[n]) φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
  hder : ∀ n : ℕ, n < 6 → ∀ x : ℝ,
    HasDerivAt (fun y : ℝ => (deriv^[n]) φ y) ((deriv^[n + 1]) φ x) x
  hcont : ∀ n : ℕ, n ≤ 6 → Continuous (fun x : ℝ => (deriv^[n]) φ x)
  hM : ∀ x : ℝ, ‖(deriv^[6]) φ x‖ ≤ M₆

variable {φ : ℝ → ℂ} {M₆ : ℝ}

/-- Each derivative up to order six is uniformly bounded. -/
theorem PhiSix_bound (h : PhiSix φ M₆) {n : ℕ} (hn : n ≤ 6) :
    ∃ M : ℝ, ∀ x : ℝ, ‖(deriv^[n]) φ x‖ ≤ M := by
  have hcont := h.hcont n hn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : (deriv^[n]) φ x = 0
  · rw [hx, norm_zero]
    exact le_max_right _ _
  · have hmem : x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) :=
      let hs := h.hsupp n hn x hx
      ⟨hs.1.le, hs.2.le⟩
    exact le_trans (hC x hmem) (le_max_left _ _)

/-- The zero-th derivative: `φ` itself is supported in `(1/3, 2/3)`. -/
theorem PhiSix_supp_zero (h : PhiSix φ M₆) :
    ∀ x : ℝ, φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  intro x hx
  exact h.hsupp 0 (by norm_num) x hx

theorem PhiSix_continuous_zero (h : PhiSix φ M₆) : Continuous φ := h.hcont 0 (by norm_num)

/-- **The derivative tower of `H0C`**: for `k < 6`, the `k`-th derivative of `H0C` is
differentiable, with derivative the `(k+1)`-st one. -/
theorem PhiSix_H0Deriv_succ (h : PhiSix φ M₆) {k : ℕ} (hk : k < 6) (y : ℝ) :
    HasDerivAt (fun z : ℝ => H0Deriv φ k z) (H0Deriv φ (k + 1) y) y := by
  refine H0Deriv_hasDerivAt (PhiSix_supp_zero h) (PhiSix_continuous_zero h)
    (hder := fun j hj => h.hder j (by omega))
    (hcont := fun j hj => h.hcont j (by omega))
    (hbound := fun j hj => PhiSix_bound h (by omega)) y

/-- The `k`-th derivative of `H0C` vanishes for `y < -1/3`. -/
theorem PhiSix_H0Deriv_eq_zero_of_lt (h : PhiSix φ M₆) {k : ℕ} (hk : k ≤ 6) {y : ℝ}
    (hy : y < -(1 / 3)) : H0Deriv φ k y = 0 := by
  unfold H0Deriv
  have hzero : ∀ u : ℝ, (2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y) = 0 := by
    intro u
    by_cases hc : 2 * φ u - φ (-u) = 0
    · simp [hc]
    by_cases hk' : (deriv^[k]) φ (u + y) = 0
    · simp [hk']
    exfalso
    have hdisj : φ u ≠ 0 ∨ φ (-u) ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact hc (by rw [hh.1, hh.2]; ring)
    have hdy := h.hsupp k hk (u + y) hk'
    rcases hdisj with h1 | h1
    · have hu := PhiSix_supp_zero h u h1
      linarith [hu.2, hdy.1, hy]
    · have hu := PhiSix_supp_zero h (-u) h1
      linarith [hu.1, hdy.1, hy]
  have hfun : (fun u : ℝ => (2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y))
      = fun _ => (0 : ℂ) := funext hzero
  rw [hfun]
  simp

/-- The `k`-th derivative of `H0C` vanishes for `4/3 < y`. -/
theorem PhiSix_H0Deriv_eq_zero_of_gt (h : PhiSix φ M₆) {k : ℕ} (hk : k ≤ 6) {y : ℝ}
    (hy : 4 / 3 < y) : H0Deriv φ k y = 0 := by
  unfold H0Deriv
  have hzero : ∀ u : ℝ, (2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y) = 0 := by
    intro u
    by_cases hc : 2 * φ u - φ (-u) = 0
    · simp [hc]
    by_cases hk' : (deriv^[k]) φ (u + y) = 0
    · simp [hk']
    exfalso
    have hdisj : φ u ≠ 0 ∨ φ (-u) ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact hc (by rw [hh.1, hh.2]; ring)
    have hdy := h.hsupp k hk (u + y) hk'
    rcases hdisj with h1 | h1
    · have hu := PhiSix_supp_zero h u h1
      linarith [hu.1, hdy.2, hy]
    · have hu := PhiSix_supp_zero h (-u) h1
      linarith [hu.2, hdy.2, hy]
  have hfun : (fun u : ℝ => (2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y))
      = fun _ => (0 : ℂ) := funext hzero
  rw [hfun]
  simp

/-- Uniform bound for the `k`-th derivative of `H0C`. -/
theorem PhiSix_H0Deriv_bound (h : PhiSix φ M₆) {k : ℕ} (hk : k ≤ 6) :
    ∃ B : ℝ, ∀ y : ℝ, ‖H0Deriv φ k y‖ ≤ B := by
  obtain ⟨M, hM⟩ := PhiSix_bound h hk
  have hc_cont : Continuous fun u : ℝ => 2 * φ u - φ (-u) :=
    (continuous_const.mul (PhiSix_continuous_zero h)).sub
      ((PhiSix_continuous_zero h).comp continuous_neg)
  have hc_int : Integrable (fun u : ℝ => 2 * φ u - φ (-u)) :=
    integrable_of_continuous_of_support_subset hc_cont isCompact_Icc
      (support_two_mul_sub_subset (PhiSix_supp_zero h))
  refine ⟨(∫ u, ‖2 * φ u - φ (-u)‖) * max M 0, fun y => ?_⟩
  have hψ : Continuous fun u : ℝ => (deriv^[k]) φ (u + y) := by
    have := h.hcont k hk
    exact this.comp (continuous_id.add continuous_const)
  have hint_prod : Integrable (fun u : ℝ =>
      ‖(2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y)‖) :=
    integrable_of_continuous_of_support_subset
      ((hc_cont.mul hψ).norm) isCompact_Icc (fun u hu => by
        have hne : ‖(2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y)‖ ≠ 0 :=
          Function.mem_support.mp hu
        have hcne : 2 * φ u - φ (-u) ≠ 0 := by
          intro h0
          exact hne (by rw [h0, zero_mul, norm_zero])
        exact support_two_mul_sub_subset (PhiSix_supp_zero h) (Function.mem_support.mpr hcne))
  calc ‖H0Deriv φ k y‖
      ≤ ∫ u, ‖(2 * φ u - φ (-u)) * (deriv^[k]) φ (u + y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u, ‖2 * φ u - φ (-u)‖ * max M 0 := by
        refine integral_mono hint_prod (hc_int.norm.mul_const _) (fun u => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (le_trans (hM (u + y)) (le_max_left _ _))
          (norm_nonneg _)
    _ = (∫ u, ‖2 * φ u - φ (-u)‖) * max M 0 :=
        integral_mul_const _ _


end BandCollapse