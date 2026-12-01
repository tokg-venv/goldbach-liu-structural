import H0Seven12Shift
import MellinBundle
import MellinDecaySix
import Mathlib

/-!
# Full assembly of Li–Liu (7.12) and (7.6): `I_N(Φ) = -c_φ · 𝔖(N)`

This module completes step (a) (reducing the double contour integral `I_N(Φ)` on
`Re s = Re z = σ ∈ (0, 1/2)` to the single contour integral on `Re w = 2σ` via translation
`u = v - t`, Fubini, and `(7.8)` `MellinBundle.Htilde0_eq_contourRHS_model`) and combines it
with steps (b)–(e) (`H0Seven12Shift.contour_SN_Htilde0_shift_PhiSix`) to prove Li–Liu's
identity (7.12)/(7.6):

  I_N(Φ) = -c_φ · 𝔖(N)

under the paper's smooth window-support and symmetry hypotheses on `Φ` / `φ = u^{-1/2} Φ`,
with no remaining integrability or auxiliary assumptions.
-/

namespace BandCollapse

open MeasureTheory Filter
open scoped Topology BigOperators

/-- The double contour integral `I_N(Φ)` of Li–Liu (7.6)/(7.12) on the lines
`Re s = Re z = σ ∈ (0, 1/2)`, written with `S_N^*(w) = 𝔖(N) · ζ(w) · P_N(w)` (the analytic
continuation of `S_N(w)` to `Re w > 0`). -/
noncomputable def doubleContourIN (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) ^ 2 *
    ∫ t : ℝ, ∫ u : ℝ,
      mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      mellin Φ ((σ : ℂ) + (u : ℂ) * Complex.I) *
      Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + (u : ℂ) * Complex.I) *
      ((singularSeries N : ℂ) *
        riemannZeta (((2 * σ : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I) *
        PNprod N (((2 * σ : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I))

/-- Helper: extract `PhiSix Φ` directly from smooth `Φ` supported with a margin inside
`(1/3, 2/3)`. -/
theorem PhiSix_of_ContDiff {Φ : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (_hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r)) :
    ∃ M₆ : ℝ, PhiSix Φ M₆ := by
  have hder : ∀ n : ℕ, n < 6 → ∀ x : ℝ,
      HasDerivAt ((deriv^[n]) Φ) ((deriv^[n + 1]) Φ x) x := by
    intro n hn x
    have hsmall : ContDiff ℝ (n + 1) Φ := by
      refine hΦ.of_le ?_
      exact_mod_cast (by omega : n + 1 ≤ 7)
    have hdiff : Differentiable ℝ (iteratedDeriv n Φ) :=
      hsmall.differentiable_iteratedDeriv' n
    have h := (hdiff x).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    simpa only [iteratedDeriv_eq_iterate] using h
  have hcont : ∀ n : ℕ, n ≤ 6 → Continuous ((deriv^[n]) Φ) := by
    intro n hn
    have h := hΦ.continuous_iteratedDeriv n (by exact_mod_cast (by omega : n ≤ 7))
    simpa only [iteratedDeriv_eq_iterate] using h
  have hsupp' : ∀ n : ℕ, n ≤ 6 → ∀ x : ℝ,
      (deriv^[n]) Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro n hn x hx
    by_contra hnot
    have hz : (deriv^[n]) Φ x = 0 := by
      by_cases hle : x ≤ 1 / 3
      · have hxr : x < 1 / 3 + r := by linarith
        have heq : Φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [IsOpen.mem_nhds isOpen_Iio hxr] with y hy
          have hy' : y < 1 / 3 + r := hy
          by_contra hne
          have := hsupp y hne
          linarith [this.1]
        exact deriv_iterate_eq_zero_of_eventuallyEq_zero heq n
      · push Not at hle
        have hge : 2 / 3 ≤ x := by
          by_contra h
          push Not at h
          exact hnot ⟨hle, h⟩
        have hxr : 2 / 3 - r < x := by linarith
        have heq : Φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxr] with y hy
          have hy' : 2 / 3 - r < y := hy
          by_contra hne
          have := hsupp y hne
          linarith [this.2]
        exact deriv_iterate_eq_zero_of_eventuallyEq_zero heq n
    exact hx hz
  obtain ⟨M₆, hM⟩ := exists_bound_of_continuous_of_support_subset (f := (deriv^[6]) Φ)
    (a := 1 / 3) (b := 2 / 3) (hcont 6 (by norm_num)) (hsupp' 6 (by norm_num))
  exact ⟨M₆, hsupp', hder, hcont, hM⟩

/-- Helper: extract `PhiModel Φ` from `PhiSix Φ`. -/
theorem PhiModel_of_PhiSix {Φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix Φ M₆) :
    ∃ M₂ MΦ : ℝ, PhiModel Φ M₂ MΦ := by
  obtain ⟨MΦ, hMΦ⟩ := PhiSix_bound hPS (n := 0) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := PhiSix_bound hPS (n := 2) (by norm_num)
  refine ⟨M₂, MΦ, ?_⟩
  exact {
    hMΦ := fun x => by simpa using hMΦ x
    hcont := hPS.hcont 0 (by norm_num)
    hM₂ := fun x => by simpa [Function.iterate_succ_apply'] using hM₂ x
    hsupp₂ := fun x hx => hPS.hsupp 2 (by norm_num) x (by simpa [Function.iterate_succ_apply'] using hx)
    hsupp := hPS.hsupp 0 (by norm_num)
    hsupp' := fun x hx => hPS.hsupp 1 (by norm_num) x (by simpa using hx)
    hdiff := fun x => by simpa using hPS.hder 0 (by norm_num) x
    hcd := by simpa using hPS.hcont 1 (by norm_num)
    hdiff' := fun x => by simpa [Function.iterate_succ_apply'] using hPS.hder 1 (by norm_num) x
    hcd' := by simpa [Function.iterate_succ_apply'] using hPS.hcont 2 (by norm_num)
  }

/-- Uniform bound on `Kminus (σ + it) (σ + iu)` for fixed `0 < σ < 1/2`, independent of `(t, u)`. -/
theorem norm_Kminus_uniform {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t u : ℝ,
      ‖Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ B := by
  let B₁ : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - σ - 1) * (1 - x) ^ (2 * σ - 1)
  let B₂ : ℝ := ∫ x in (0 : ℝ)..1, x ^ (1 / 2 - σ - 1) * (1 - x) ^ (1 / 2 - σ - 1)
  refine ⟨max (B₁ + B₁ + B₂) 0, le_max_right _ _, fun t u => ?_⟩
  have h1 : ((1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)).re = 1 / 2 - σ := by simp
  have h2 : ((1 / 2 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)).re = 1 / 2 - σ := by simp
  have h3 : (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I)).re = 2 * σ := by
    simp
    ring
  have hp1 : 0 < ((1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by rw [h1]; linarith
  have hp2 : 0 < ((1 / 2 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)).re := by rw [h2]; linarith
  have hp3 : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I)).re := by
    rw [h3]; linarith
  have b1 := norm_Beta_le hp1 hp3
  have b2 := norm_Beta_le hp2 hp3
  have b3 := norm_Beta_le hp1 hp2
  rw [h1, h3] at b1
  rw [h2, h3] at b2
  rw [h1, h2] at b3
  unfold Kminus
  have ht1 := norm_sub_le
    (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
        (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I)) +
      Beta (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I))
        (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I)))
    (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
        (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I)))
  have ht2 := norm_add_le
    (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
        (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I)))
    (Beta (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I))
        (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I)))
  exact le_trans (by linarith [ht1, ht2, b1, b2, b3]) (le_max_left _ _)

/-- Helper: `Beta` is continuous on `{Re > 0} × {Re > 0}` via the Gamma representation. -/
private lemma continuous_Beta_comp {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfpos : ∀ p, 0 < (f p).re) (hgpos : ∀ p, 0 < (g p).re) :
    Continuous (fun p : ℝ × ℝ => Beta (f p) (g p)) := by
  have heq : (fun p : ℝ × ℝ => Beta (f p) (g p)) =
      fun p => Complex.Gamma (f p) * Complex.Gamma (g p) / Complex.Gamma (f p + g p) := by
    funext p
    exact Beta_eq_Gamma (hfpos p) (hgpos p)
  rw [heq]
  have hG : ∀ h : ℝ × ℝ → ℂ, Continuous h → (∀ p, 0 < (h p).re) →
      Continuous (fun p => Complex.Gamma (h p)) := by
    intro h hh hpos
    refine continuous_iff_continuousAt.mpr (fun p => ?_)
    have hd : DifferentiableAt ℂ Complex.Gamma (h p) := by
      refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
      have hre := congrArg Complex.re hm
      simp at hre
      have := hpos p
      linarith
    exact ContinuousAt.comp (g := Complex.Gamma) (f := h) hd.continuousAt hh.continuousAt
  refine ((hG f hf hfpos).mul (hG g hg hgpos)).div
    (hG (fun p => f p + g p) (hf.add hg) (fun p => by simp [hfpos p, hgpos p, add_pos]))
    (fun p => Complex.Gamma_ne_zero_of_re_pos (by simp [hfpos p, hgpos p, add_pos]))

/-- Continuity of `mellin Φ` on a vertical line `Re s = σ > 0` for a window-supported continuous
function `Φ`. -/
private lemma continuous_mellin_vertical_of_window {Φ : ℝ → ℂ} (hcont : Continuous Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨B, hB⟩ := exists_bound_of_continuous_of_support_subset hcont hsupp
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have hd : DifferentiableAt ℂ (mellin Φ) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := σ + 1) (b := 0)
      (hcont.locallyIntegrable.locallyIntegrableOn _) ?_ ?_ ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with x hx
      have h0 : Φ x = 0 := by
        by_contra hne
        linarith [(hsupp x hne).2]
      rw [h0, norm_zero, one_mul]
      exact norm_nonneg _
    · simp
    · refine Asymptotics.IsBigO.of_bound (max B 0) ?_
      filter_upwards with x
      rw [show -(0 : ℝ) = 0 by norm_num, Real.rpow_zero, norm_one, mul_one]
      exact le_trans (hB x) (le_max_left _ _)
    · simp [hσ]
  have hline : ContinuousAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * Complex.I) t :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  exact ContinuousAt.comp (g := mellin Φ)
    (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * Complex.I) hd.continuousAt hline

/-- Linear growth bound for `S_N^*(a + iv) = 𝔖(N) · ζ(a + iv) · P_N(a + iv)` for ALL `v : ℝ`
on a vertical line `0 < a < 1` (extending `norm_SN_analytic_strip_le` across `|v| < 1`). -/
theorem norm_SN_analytic_line_le (N : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖(singularSeries N : ℂ) *
        riemannZeta ((a : ℂ) + (v : ℂ) * Complex.I) *
        PNprod N ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C * (1 + |v|) := by
  obtain ⟨C1, hC1, hstrip⟩ := norm_SN_analytic_strip_le N (a := a) (b := a) ha0
  have hcont : Continuous (fun v : ℝ =>
      (singularSeries N : ℂ) *
        riemannZeta ((a : ℂ) + (v : ℂ) * Complex.I) *
        PNprod N ((a : ℂ) + (v : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr (fun v => ?_)
    have hw_ne1 : (a : ℂ) + (v : ℂ) * Complex.I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hw_pos : 0 < ((a : ℂ) + (v : ℂ) * Complex.I).re := by simp [ha0]
    have hline : ContinuousAt (fun x : ℝ => (a : ℂ) + (x : ℂ) * Complex.I) v :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hz : ContinuousAt (fun x : ℝ => riemannZeta ((a : ℂ) + (x : ℂ) * Complex.I)) v :=
      ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ => (a : ℂ) + (x : ℂ) * Complex.I)
        (differentiableAt_riemannZeta hw_ne1).continuousAt hline
    have hp : ContinuousAt (fun x : ℝ => PNprod N ((a : ℂ) + (x : ℂ) * Complex.I)) v :=
      ContinuousAt.comp (g := PNprod N) (f := fun x : ℝ => (a : ℂ) + (x : ℂ) * Complex.I)
        (PNprod_differentiableAt hw_pos).continuousAt hline
    exact (continuousAt_const.mul hz).mul hp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  let C : ℝ := max C1 (max M 1)
  have hCpos : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hCpos, fun v => ?_⟩
  by_cases hv : 1 ≤ |v|
  · exact le_trans (hstrip a ⟨le_refl a, le_refl a⟩ v hv)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hv
    have hmem : v ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hv.le
    have h1 : ‖(singularSeries N : ℂ) * riemannZeta ((a : ℂ) + (v : ℂ) * Complex.I) *
        PNprod N ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ M := hM v hmem
    have h2 : M ≤ C := le_trans (le_max_left M 1) (le_max_right C1 _)
    have h3 : (1 : ℝ) ≤ 1 + |v| := by linarith [abs_nonneg v]
    nlinarith [h1, h2, h3, hCpos]

/-- Helper: `(t, v) ↦ (1 + t^2)⁻¹ * (1 + (v - t)^2)⁻¹` is integrable on `ℝ × ℝ`
(via Tonelli + translation invariance). -/
private lemma integrable_prod_inv_sq_shear :
    Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹) := by
  have hcont : Continuous (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹) := by
    refine Continuous.mul ?_ ?_
    · exact Continuous.inv₀ (by fun_prop) (fun p => by positivity)
    · exact Continuous.inv₀ (by fun_prop) (fun p => by positivity)
  rw [Measure.volume_eq_prod, integrable_prod_iff hcont.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall (fun t => ?_)
    have h1 : Integrable (fun v : ℝ => (1 + (v - t) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_sub_right t
    exact h1.const_mul (1 + t ^ 2)⁻¹
  · have hnorm_eq : (fun t : ℝ => ∫ v : ℝ, ‖(1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹‖)
        = fun t : ℝ => (∫ u : ℝ, (1 + u ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
      funext t
      have hpos : ∀ v : ℝ, ‖(1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹‖
          = (1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹ := fun v =>
        Real.norm_of_nonneg (by positivity)
      simp_rw [hpos]
      rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) t, mul_comm]
    rw [hnorm_eq]
    exact integrable_inv_one_add_sq.const_mul _

/-- **Step (a) of (7.12): reduction from double contour to single contour on `Re w = 2σ`.**
Uses translation invariance `u = v - t`, Fubini on `ℝ × ℝ` (justified by `(7.1)` six-fold
Mellin decay, uniform boundedness of `K_-`, and `(4.6)` linear growth of `S_N^*`), and `(7.8)`
(`MellinBundle.Htilde0_eq_contourRHS_model`). -/
theorem doubleContourIN_eq_single_contour (N : ℕ) (Φ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 1 / 2) :
    doubleContourIN N Φ σ =
      (1 / (2 * Real.pi) : ℝ) • ∫ v : ℝ,
        ((singularSeries N : ℂ) *
          riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
          PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
          Htilde0 (H0Weight Φ) (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
  obtain ⟨M₆, hPSΦ⟩ := PhiSix_of_ContDiff hr hr2 hΦ hsupp
  obtain ⟨M₂, MΦ, hPM⟩ := PhiModel_of_PhiSix hPSΦ
  -- Step 1: Change of variables u = v - t in the inner integral.
  let G : ℝ → ℝ → ℂ := fun t v =>
    mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
    mellin Φ ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I) *
    Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I) *
    ((singularSeries N : ℂ) *
      riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
      PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I))
  have hshift_inner : ∀ t : ℝ,
      (∫ u : ℝ,
        mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        mellin Φ ((σ : ℂ) + (u : ℂ) * Complex.I) *
        Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + (u : ℂ) * Complex.I) *
        ((singularSeries N : ℂ) *
          riemannZeta (((2 * σ : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I) *
          PNprod N (((2 * σ : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I)))
      = ∫ v : ℝ, G t v := by
    intro t
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ =>
        mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        mellin Φ ((σ : ℂ) + (u : ℂ) * Complex.I) *
        Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + (u : ℂ) * Complex.I) *
        ((singularSeries N : ℂ) *
          riemannZeta (((2 * σ : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I) *
          PNprod N (((2 * σ : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I))) t
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
    have htv : t + (v - t) = v := by ring
    simp only [G, htv]
  -- Step 2: Fubini integrability of Function.uncurry G on ℝ × ℝ.
  have hG_cont : Continuous (Function.uncurry G) := by
    have hm : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_mellin_vertical_of_window (hPSΦ.hcont 0 (by norm_num)) (hPSΦ.hsupp 0 (by norm_num)) hσ0
    have hm1 : Continuous (fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)) :=
      hm.comp continuous_fst
    have hm2 : Continuous (fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + ((p.2 - p.1 : ℝ) : ℂ) * Complex.I)) :=
      hm.comp (continuous_snd.sub continuous_fst)
    let f1 : ℝ × ℝ → ℂ := fun p => (1 / 2 : ℂ) - ((σ : ℂ) + (p.1 : ℂ) * Complex.I)
    let f2 : ℝ × ℝ → ℂ := fun p => (1 / 2 : ℂ) - ((σ : ℂ) + ((p.2 - p.1 : ℝ) : ℂ) * Complex.I)
    let f3 : ℝ × ℝ → ℂ := fun p =>
      ((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + ((p.2 - p.1 : ℝ) : ℂ) * Complex.I)
    have hf1c : Continuous f1 := by unfold f1; fun_prop
    have hf2c : Continuous f2 := by unfold f2; fun_prop
    have hf3c : Continuous f3 := by unfold f3; fun_prop
    have hf1p : ∀ p, 0 < (f1 p).re := fun p => by simp [f1]; linarith
    have hf2p : ∀ p, 0 < (f2 p).re := fun p => by simp [f2]; linarith
    have hf3p : ∀ p, 0 < (f3 p).re := fun p => by simp [f3]; linarith
    have hKc : Continuous (fun p : ℝ × ℝ =>
        Kminus ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((σ : ℂ) + ((p.2 - p.1 : ℝ) : ℂ) * Complex.I)) := by
      unfold Kminus
      exact ((continuous_Beta_comp hf1c hf3c hf1p hf3p).add
        (continuous_Beta_comp hf2c hf3c hf2p hf3p)).sub
        (continuous_Beta_comp hf1c hf2c hf1p hf2p)
    have hSNc : Continuous (fun v : ℝ =>
        (singularSeries N : ℂ) *
          riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
          PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr (fun v => ?_)
      have hw_ne1 : (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hw_pos : 0 < (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I).re := by simp; linarith
      have hline : ContinuousAt (fun x : ℝ => ((2 * σ : ℝ) : ℂ) + (x : ℂ) * Complex.I) v :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hz : ContinuousAt (fun x : ℝ => riemannZeta (((2 * σ : ℝ) : ℂ) + (x : ℂ) * Complex.I)) v :=
        ContinuousAt.comp (g := riemannZeta)
          (f := fun x : ℝ => ((2 * σ : ℝ) : ℂ) + (x : ℂ) * Complex.I)
          (differentiableAt_riemannZeta hw_ne1).continuousAt hline
      have hp : ContinuousAt (fun x : ℝ => PNprod N (((2 * σ : ℝ) : ℂ) + (x : ℂ) * Complex.I)) v :=
        ContinuousAt.comp (g := PNprod N)
          (f := fun x : ℝ => ((2 * σ : ℝ) : ℂ) + (x : ℂ) * Complex.I)
          (PNprod_differentiableAt hw_pos).continuousAt hline
      exact (continuousAt_const.mul hz).mul hp
    exact ((hm1.mul hm2).mul hKc).mul (hSNc.comp continuous_snd)
  have hG_int : Integrable (Function.uncurry G) := by
    obtain ⟨CΦ, hCΦ⟩ := norm_mellin_decay_six (Φ := Φ) (M₆ := M₆) (a := σ) (b := σ) hσ0
      hPSΦ.hder (fun n hn => hPSΦ.hcont (n + 1) (by omega)) hPSΦ.hsupp hPSΦ.hM
    have hCΦ_nn : 0 ≤ CΦ := by
      have h0 := hCΦ σ ⟨le_refl σ, le_refl σ⟩ 0
      have : 0 ≤ CΦ / (1 + |(0 : ℝ)|) ^ 6 := le_trans (norm_nonneg _) h0
      simpa using this
    obtain ⟨BK, hBK_nn, hBK⟩ := norm_Kminus_uniform hσ0 hσ2
    obtain ⟨CS, hCS_pos, hCS⟩ := norm_SN_analytic_line_le N (a := 2 * σ) (by linarith) (by linarith)
    let K : ℝ := CΦ * CΦ * BK * CS
    have hdom : Integrable (fun p : ℝ × ℝ => K * ((1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹)) :=
      integrable_prod_inv_sq_shear.const_mul K
    refine hdom.mono' hG_cont.aestronglyMeasurable (Eventually.of_forall (fun p => ?_))
    rcases p with ⟨t, v⟩
    change ‖G t v‖ ≤ K * ((1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹)
    have h1 := hCΦ σ ⟨le_refl σ, le_refl σ⟩ t
    have h2 := hCΦ σ ⟨le_refl σ, le_refl σ⟩ (v - t)
    have h3 := hBK t (v - t)
    have h4 := hCS v
    have htri : 1 + |v| ≤ (1 + |t|) * (1 + |v - t|) := by
      have hv : |v| ≤ |t| + |v - t| := by
        calc |v| = |t + (v - t)| := by ring_nf
          _ ≤ |t| + |v - t| := abs_add_le t (v - t)
      nlinarith [abs_nonneg t, abs_nonneg (v - t)]
    have hp1 : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 5 := by
      have hsq : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 5 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by norm_num)
      exact le_trans hsq hpow
    have hp2 : (1 : ℝ) + (v - t) ^ 2 ≤ (1 + |v - t|) ^ 5 := by
      have hsq : (1 : ℝ) + (v - t) ^ 2 ≤ (1 + |v - t|) ^ 2 := by
        nlinarith [sq_abs (v - t), abs_nonneg (v - t)]
      have hpow : (1 + |v - t|) ^ 2 ≤ (1 + |v - t|) ^ 5 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg (v - t)]) (by norm_num)
      exact le_trans hsq hpow
    have hinv1 : ((1 + |t|) ^ 5)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hp1
    have hinv2 : ((1 + |v - t|) ^ 5)⁻¹ ≤ (1 + (v - t) ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hp2
    have hprod_le : (1 + |v|) / ((1 + |t|) ^ 6 * (1 + |v - t|) ^ 6)
        ≤ (1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹ := by
      have hpos1 : (0 : ℝ) < 1 + |t| := by positivity
      have hpos2 : (0 : ℝ) < 1 + |v - t| := by positivity
      calc (1 + |v|) / ((1 + |t|) ^ 6 * (1 + |v - t|) ^ 6)
          ≤ ((1 + |t|) * (1 + |v - t|)) / ((1 + |t|) ^ 6 * (1 + |v - t|) ^ 6) :=
            div_le_div_of_nonneg_right htri (by positivity)
        _ = ((1 + |t|) ^ 5)⁻¹ * ((1 + |v - t|) ^ 5)⁻¹ := by
            field_simp [hpos1.ne', hpos2.ne']
        _ ≤ (1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹ :=
            mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
    simp only [G, norm_mul]
    have hnorm_prod :
        ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖mellin Φ ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖ *
          ‖Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖ *
          (‖(singularSeries N : ℂ)‖ *
            ‖riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ *
            ‖PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖)
        ≤ (CΦ / (1 + |t|) ^ 6) * (CΦ / (1 + |v - t|) ^ 6) * BK * (CS * (1 + |v|)) := by
      have h4' : ‖(singularSeries N : ℂ)‖ *
            ‖riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ *
            ‖PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ CS * (1 + |v|) := by
        simpa only [norm_mul] using h4
      have hab1 : ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖mellin Φ ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖
          ≤ (CΦ / (1 + |t|) ^ 6) * (CΦ / (1 + |v - t|) ^ 6) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hab2 : ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖mellin Φ ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖ *
            ‖Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖
          ≤ (CΦ / (1 + |t|) ^ 6) * (CΦ / (1 + |v - t|) ^ 6) * BK :=
        mul_le_mul hab1 h3 (norm_nonneg _) (by positivity)
      exact mul_le_mul hab2 h4' (by positivity) (by positivity)
    calc ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖mellin Φ ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖ *
          ‖Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I)‖ *
          (‖(singularSeries N : ℂ)‖ *
            ‖riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ *
            ‖PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖)
        ≤ (CΦ / (1 + |t|) ^ 6) * (CΦ / (1 + |v - t|) ^ 6) * BK * (CS * (1 + |v|)) := hnorm_prod
      _ = K * ((1 + |v|) / ((1 + |t|) ^ 6 * (1 + |v - t|) ^ 6)) := by
          simp only [K, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ K * ((1 + t ^ 2)⁻¹ * (1 + (v - t) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod_le (by simp only [K]; positivity)
  -- Step 3: Swap integrals and identify the inner t-integral with Htilde0 via (7.8).
  unfold doubleContourIN
  simp_rw [hshift_inner]
  rw [integral_integral_swap hG_int]
  have hinner_eq : ∀ v : ℝ,
      (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, G t v)
      = ((singularSeries N : ℂ) *
          riemannZeta (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) *
          PNprod N (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
          Htilde0 (H0Weight Φ) (((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
    intro v
    set w : ℂ := ((2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I with hw_def
    have hmh : ModelHyp Φ M₂ MΦ σ w := {
      toPhiModel := hPM
      hσ2 := hσ2
      hw := by simp [hw_def]; linarith
      hσw := by simp [hw_def]
    }
    have h78 : Htilde0 (H0Weight Φ) w = contourRHS Φ σ w :=
      Htilde0_eq_contourRHS_model hmh
    rw [h78]
    unfold contourRHS
    have hpull : (∫ t : ℝ, G t v) =
        (∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Kminus ((σ : ℂ) + (t : ℂ) * Complex.I) (w - ((σ : ℂ) + (t : ℂ) * Complex.I))) *
        ((singularSeries N : ℂ) * riemannZeta w * PNprod N w) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      have hdiff : w - ((σ : ℂ) + (t : ℂ) * Complex.I) =
          (σ : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I := by
        simp only [hw_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      dsimp only [G]
      rw [hdiff, hw_def]
    rw [hpull]
    ring
  rw [pow_two, mul_assoc, ← integral_const_mul]
  simp_rw [hinner_eq]
  rw [Complex.real_smul]
  push_cast
  rfl

/-- **Li–Liu (7.12) and (7.6), complete end-to-end:**
For any `N > 0`, any `C^7` function `Φ` supported with a margin inside `(1/3, 2/3)` whose
weight `φ(u) = u^{-1/2} Φ(u)` is symmetric (`φ(u) = φ(1 - u)`), and any `σ ∈ (0, 1/2)`:

  I_N(Φ) = -c_φ · 𝔖(N).

Combines step (a) (`doubleContourIN_eq_single_contour`), (7.8) (`MellinBundle`), (7.9)
(`H0Weight`), (7.10)–(7.11) (`H0Seven12`), Lemma 4.3 Euler product (`H0Seven12SN`),
(4.6) growth bounds (`H0Seven12Zeta`), removable singularity and contour shift (`H0Seven12Shift`),
and Mellin inversion on `Re w = 3/2` (`H0Seven12Inv`). -/
theorem seven12_double_contour_eq {N : ℕ} (hN : 0 < N)
    (Φ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hφsym : ∀ u : ℝ, H0Weight Φ u = H0Weight Φ (1 - u))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 1 / 2) :
    doubleContourIN N Φ σ = -cphiC (H0Weight Φ) * (singularSeries N : ℂ) := by
  rw [doubleContourIN_eq_single_contour N Φ hr hr2 hΦ hsupp hσ0 hσ2]
  obtain ⟨M₆, hPS⟩ := PhiSix_H0Weight hr hr2 hΦ hsupp
  exact contour_SN_Htilde0_shift_PhiSix hN hPS hφsym (by linarith : 0 < 2 * σ)
    (by linarith : 2 * σ < 1)

end BandCollapse
