import H0DecayNine

namespace BandCollapse

open MeasureTheory
open Filter
open scoped Topology

/-!
# The paper's weight `φ(u) = u^{-1/2} Φ(u)` and its `C^6` model

Li–Liu use the weight `φ(u) = u^{-1/2} Φ(u) = (√u)⁻¹ Φ(u)`, where `Φ` is smooth and
compactly supported inside `(1/3, 2/3)`.  The decay theorem `(7.9)`
(`norm_Htilde0_decay_six`) takes the `C^6` model hypotheses on `φ` as an assumption.
This file supplies the bridge: from smoothness of `Φ` (with a small margin `r` so that all
derivatives of `φ` are supported in the open window) we construct the `PhiSix` bundle, and
deduce `(7.9)` directly from hypotheses on `Φ`.

The margin hypothesis is `Φ x ≠ 0 → x ∈ (1/3 + r, 2/3 - r)` with `0 < r < 1/6`: this is
the usual "compactly supported inside the open window" assumption, which guarantees that
`φ` vanishes on a neighbourhood of the boundary of the window, so that every derivative of
`φ` is supported in the open window `(1/3, 2/3)` — exactly what `PhiSix` records. -/

variable {Φ : ℝ → ℂ}

/-- The paper's weight `φ(u) = u^{-1/2} Φ(u) = (√u)⁻¹ Φ(u)`. -/
noncomputable def H0Weight (Φ : ℝ → ℂ) : ℝ → ℂ := fun u => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u

/-- `deriv` of a function that vanishes eventually at `x` is zero at `x`. -/
theorem deriv_eq_zero_of_eventuallyEq_zero {g : ℝ → ℂ} {x : ℝ}
    (h : g =ᶠ[𝓝 x] 0) : deriv g x = 0 := by
  have hd : deriv g x = deriv (fun _ : ℝ => (0 : ℂ)) x := Filter.EventuallyEq.deriv_eq h
  simpa using hd

/-- If `g` vanishes on a neighbourhood of `x`, then on a neighbourhood of `x` every iterated
derivative of `g` vanishes. -/
theorem exists_open_zero_iteratedDeriv {g : ℝ → ℂ} {x : ℝ} (h : g =ᶠ[𝓝 x] 0) :
    ∀ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, iteratedDeriv n g y = 0 := by
  intro n
  induction n with
  | zero =>
    rcases Metric.mem_nhds_iff.mp h with ⟨ε, hε, hball⟩
    refine ⟨Metric.ball x (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
    intro y hy
    have : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball] at hy ⊢
      linarith
    simpa [iteratedDeriv_zero] using hball this
  | succ n ih =>
    obtain ⟨U, hU, hxU, hz⟩ := ih
    refine ⟨U, hU, hxU, fun y hy => ?_⟩
    rw [iteratedDeriv_succ]
    refine deriv_eq_zero_of_eventuallyEq_zero ?_
    filter_upwards [hU.mem_nhds hy] with z hz'
    exact hz z hz'

/-- Every iterated derivative of a function vanishing on a neighbourhood of `x` vanishes at
`x`. -/
theorem deriv_iterate_eq_zero_of_eventuallyEq_zero {g : ℝ → ℂ} {x : ℝ}
    (h : g =ᶠ[𝓝 x] 0) (n : ℕ) : (deriv^[n]) g x = 0 := by
  obtain ⟨U, _, hxU, hU⟩ := exists_open_zero_iteratedDeriv (g := g) (x := x) h n
  have := hU x hxU
  simpa only [iteratedDeriv_eq_iterate] using this

/-- `H0Weight Φ` vanishes below the window. -/
theorem H0Weight_eq_zero_of_lt {r : ℝ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r)) {u : ℝ}
    (hu : u < 1 / 3 + r) : H0Weight Φ u = 0 := by
  unfold H0Weight
  by_cases h0 : u ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos h0]
    simp
  · push Not at h0
    have hΦ : Φ u = 0 := by
      by_contra hne
      have := hsupp u hne
      linarith [this.1]
    rw [hΦ, mul_zero]

/-- `H0Weight Φ` vanishes above the window. -/
theorem H0Weight_eq_zero_of_gt {r : ℝ} (_hr2 : r < 1 / 6)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r)) {u : ℝ}
    (hu : 2 / 3 - r < u) : H0Weight Φ u = 0 := by
  unfold H0Weight
  have hΦ : Φ u = 0 := by
    by_contra hne
    have := hsupp u hne
    linarith [this.2]
  rw [hΦ, mul_zero]

/-- The paper's weight is `C^6` (indeed `C^7`) when `Φ` is smooth and supported with a small
margin inside the window. -/
theorem contDiff_H0Weight {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r)) :
    ContDiff ℝ 7 (H0Weight Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x < 1 / 3 + r
  · have heq : H0Weight Φ =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hx] with y hy
      exact H0Weight_eq_zero_of_lt hsupp hy
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at hx
    have hxpos : 0 < x := by linarith
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hsqrt : ContDiffAt ℝ 7 (fun u : ℝ => Real.sqrt u) x :=
      Real.contDiffAt_sqrt hxne
    have hcast : ContDiffAt ℝ 7 (fun u : ℝ => (Real.sqrt u : ℂ)) x :=
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (RCLike.ofRealCLM (K := ℂ))).comp_contDiffAt x hsqrt
    have hval : (((Real.sqrt x : ℝ)) : ℂ) ≠ 0 := by
      have h : (Real.sqrt x : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hxpos
      exact_mod_cast h
    have hinv : ContDiffAt ℝ 7 (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹) x :=
      hcast.inv hval
    have hprod : ContDiffAt ℝ 7 (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) x :=
      hinv.mul hΦ.contDiffAt
    exact hprod

/-- Continuity and boundedness of an iterated derivative of a smooth compactly supported
function: a `C^N` function all of whose iterated derivatives support is contained in the
open window has each iterated derivative (`n ≤ N`) continuous and bounded. -/
theorem exists_bound_of_continuous_of_support_subset {f : ℝ → ℂ} {a b : ℝ}
    (hcont : Continuous f) (hsupp : ∀ x : ℝ, f x ≠ 0 → x ∈ Set.Ioo a b) :
    ∃ B : ℝ, ∀ x : ℝ, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hcont.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hmem : x ∈ Set.Ioo a b
  · exact le_trans (hB x ⟨hmem.1.le, hmem.2.le⟩) (le_max_left _ _)
  · have hzero : f x = 0 := by
      by_contra hne
      exact hmem (hsupp x hne)
    rw [hzero, norm_zero]
    exact le_max_right _ _

/-- **The bridge.**  For smooth `Φ` supported with a margin inside `(1/3, 2/3)`, the paper's
weight `φ(u) = u^{-1/2} Φ(u)` satisfies the `C^6` model hypotheses `PhiSix`. -/
theorem PhiSix_H0Weight {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r)) :
    ∃ M₆ : ℝ, PhiSix (H0Weight Φ) M₆ := by
  have hC : ContDiff ℝ 7 (H0Weight Φ) := contDiff_H0Weight hr hr2 hΦ hsupp
  have hder : ∀ n : ℕ, n < 6 → ∀ x : ℝ,
      HasDerivAt ((deriv^[n]) (H0Weight Φ)) ((deriv^[n + 1]) (H0Weight Φ) x) x := by
    intro n hn x
    have hsmall : ContDiff ℝ (n + 1) (H0Weight Φ) := by
      refine hC.of_le ?_
      exact_mod_cast (by omega : n + 1 ≤ 7)
    have hdiff : Differentiable ℝ (iteratedDeriv n (H0Weight Φ)) :=
      hsmall.differentiable_iteratedDeriv' n
    have h := (hdiff x).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    simpa only [iteratedDeriv_eq_iterate] using h
  have hcont : ∀ n : ℕ, n ≤ 6 → Continuous ((deriv^[n]) (H0Weight Φ)) := by
    intro n hn
    have h := hC.continuous_iteratedDeriv n ?_
    · simpa only [iteratedDeriv_eq_iterate] using h
    · exact_mod_cast (by omega : n ≤ 7)
  have hsupp' : ∀ n : ℕ, n ≤ 6 → ∀ x : ℝ,
      (deriv^[n]) (H0Weight Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro n hn x hx
    by_contra hnot
    have hz : (deriv^[n]) (H0Weight Φ) x = 0 := by
      by_cases hle : x ≤ 1 / 3
      · have hxr : x < 1 / 3 + r := by linarith
        have heq : H0Weight Φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [IsOpen.mem_nhds isOpen_Iio hxr] with y hy
          exact H0Weight_eq_zero_of_lt hsupp hy
        exact deriv_iterate_eq_zero_of_eventuallyEq_zero heq n
      · push Not at hle
        have hge : 2 / 3 ≤ x := by
          by_contra h
          push Not at h
          exact hnot ⟨hle, h⟩
        have hxr : 2 / 3 - r < x := by linarith
        have heq : H0Weight Φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxr] with y hy
          exact H0Weight_eq_zero_of_gt hr2 hsupp hy
        exact deriv_iterate_eq_zero_of_eventuallyEq_zero heq n
    exact hx hz
  obtain ⟨M₆, hM⟩ := exists_bound_of_continuous_of_support_subset (f := (deriv^[6]) (H0Weight Φ))
    (a := 1 / 3) (b := 2 / 3) (hcont 6 (by norm_num)) (hsupp' 6 (by norm_num))
  refine ⟨M₆, ?_⟩
  exact ⟨hsupp', hder, hcont, hM⟩

/-- **(7.9) from hypotheses on `Φ`.**  For smooth `Φ` supported with a margin inside
`(1/3, 2/3)`, `Htilde0 (u^{-1/2}Φ)` decays like `|Im s|^{-6}` on compact subsets of
`Re s > 0`. -/
theorem norm_Htilde0_decay_six_of_Phi (Φ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ) (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Htilde0 (H0Weight Φ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6 := by
  obtain ⟨M₆, hM⟩ := PhiSix_H0Weight hr hr2 hΦ hsupp
  exact norm_Htilde0_decay_six hM ha hab

end BandCollapse