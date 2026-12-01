import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Vertical contour shift via Cauchy's theorem on rectangles

Candidate PR for `Mathlib/Analysis/Complex/CauchyIntegral.lean` (or
`Mathlib/Analysis/MellinTransform.lean`).

## Main results

* `Complex.verticalIntegral_eq_of_differentiableOn_strip`: if `g : ℂ → E` is continuous on the
  closed vertical strip `[a, b] ×ℂ ℝ`, complex-differentiable on the open strip `(a, b) ×ℂ ℝ`,
  vertically integrable on both boundary lines `Re w = a` and `Re w = b`, and its horizontal
  integrals `∫ x in a..b, g (x ± i T)` tend to `0` as `T → ∞`, then
  `∫ t : ℝ, g (a + t * I) = ∫ t : ℝ, g (b + t * I)`.
* `Complex.verticalIntegral_eq_of_decay_sq`: convenient specialization when `g` is continuous on
  the closed strip, differentiable on the open strip, and satisfies `‖g (σ + t * I)‖ ≤ C / (1 + |t|)²`
  uniformly for `σ ∈ [a, b]` and `1 ≤ |t|`.
-/

open MeasureTheory Filter
open scoped Topology Complex

namespace Complex

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Vertical contour shift on a strip `[a, b] ×ℂ ℝ`.**
If `g : ℂ → E` is continuous on the closed vertical strip `[a, b] ×ℂ ℝ`, complex-differentiable on
the open strip `(a, b) ×ℂ ℝ`, vertically integrable on both lines `Re w = a` and `Re w = b`, and the
horizontal integrals `∫ x in a..b, g (x + T * I)` and `∫ x in a..b, g (x - T * I)` vanish as
`T → ∞`, then the two vertical line integrals are equal. -/
theorem verticalIntegral_eq_of_differentiableOn_strip {g : ℂ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b ×ℂ Set.univ))
    (hhol : DifferentiableOn ℂ g (Set.Ioo a b ×ℂ Set.univ))
    (hint_a : VerticalIntegrable g a) (hint_b : VerticalIntegrable g b)
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * I)) = ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * I) := by
  have hrect : ∀ T : ℝ, 0 < T →
      I • ((∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * I)))
      = (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    intro T _
    set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
    set w : ℂ := (b : ℂ) + (T : ℂ) * I
    have hzre : z.re = a := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = b := by simp [w]
    have hwim : w.im = T := by simp [w]
    have hsub_closed :
        (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ (Set.Icc a b ×ℂ Set.univ) := by
      intro u hu
      have hure : u.re ∈ Set.uIcc a b := by simpa [hzre, hwre] using hu.1
      rw [Set.uIcc_of_le hab] at hure
      exact ⟨hure, trivial⟩
    have hsub_open :
        (Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im)) ⊆
          (Set.Ioo a b ×ℂ Set.univ) := by
      intro u hu
      have hure : u.re ∈ Set.Ioo (min a b) (max a b) := by simpa [hzre, hwre] using hu.1
      rw [min_eq_left hab, max_eq_right hab] at hure
      exact ⟨hure, trivial⟩
    have hcauchy := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      g z w (hcont.mono hsub_closed) (hhol.mono hsub_open)
    simp only [hzre, hzim, hwre, hwim, Complex.ofReal_neg] at hcauchy ⊢
    rw [smul_sub]
    calc I • (∫ y in -T..T, g (↑b + ↑y * I)) - I • (∫ y in -T..T, g (↑a + ↑y * I))
        = (∫ x in a..b, g (↑x + ↑T * I)) - (∫ x in a..b, g (↑x + -↑T * I)) +
          ((∫ x in a..b, g (↑x + -↑T * I)) - (∫ x in a..b, g (↑x + ↑T * I)) +
            I • (∫ y in -T..T, g (↑b + ↑y * I)) - I • (∫ y in -T..T, g (↑a + ↑y * I))) := by
          abel
      _ = (∫ x in a..b, g (↑x + ↑T * I)) - (∫ x in a..b, g (↑x + -↑T * I)) + 0 := by
          rw [hcauchy]
      _ = (∫ x in a..b, g (↑x + ↑T * I)) - (∫ x in a..b, g (↑x + -↑T * I)) := add_zero _
  have hvert_a : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have hvert_b : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have hlim_lhs : Tendsto (fun T : ℝ =>
      I • ((∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (I • ((∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * I))))) :=
    (hvert_b.sub hvert_a).const_smul I
  have hlim_rhs : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    simpa using htop.sub hbot
  have hlim_lhs' : Tendsto (fun T : ℝ =>
      I • ((∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 0) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hzero : I • ((∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * I))) = 0 :=
    tendsto_nhds_unique hlim_lhs hlim_lhs'
  have hdiff : (∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * I)) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left I_ne_zero
  exact (sub_eq_zero.mp hdiff).symm

omit [NormedSpace ℂ E] in
private lemma integrable_of_continuous_decay_sq {h : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hcont : Continuous h) (hdecay : ∀ t : ℝ, 1 ≤ |t| → ‖h t‖ ≤ C / (1 + |t|) ^ 2) :
    Integrable h := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  let K : ℝ := max (2 * max M 0) C
  have hdom : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
  by_cases ht : 1 ≤ |t|
  · have hsq : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [sq_abs t, abs_nonneg t]
    calc ‖h t‖ ≤ C / (1 + |t|) ^ 2 := hdecay t ht
      _ = C * ((1 + |t|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ C * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr hsq) hC
      _ ≤ K * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hlt : |t| < 1 := lt_of_not_ge ht
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hlt.le
    have hht : ‖h t‖ ≤ max M 0 := le_trans (hM t hmem) (le_max_left M 0)
    have h1t : (1 : ℝ) + t ^ 2 ≤ 2 := by
      have htsq : t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t, hlt]
      linarith
    have hinv : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
      (inv_le_inv₀ (by norm_num) (by positivity)).mpr h1t
    calc ‖h t‖ ≤ max M 0 := hht
      _ = (2 * max M 0) * (2 : ℝ)⁻¹ := by ring
      _ ≤ (2 * max M 0) * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ K * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Vertical contour shift under uniform quadratic decay `O((1 + |t|)⁻²)` on a strip.** -/
theorem verticalIntegral_eq_of_decay_sq {g : ℂ → E} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hcont : ContinuousOn g (Set.Icc a b ×ℂ Set.univ))
    (hhol : DifferentiableOn ℂ g (Set.Ioo a b ×ℂ Set.univ))
    (hdecay : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / (1 + |t|) ^ 2) :
    (∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * I)) = ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * I) := by
  have hcont_line : ∀ σ ∈ Set.Icc a b,
      Continuous (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hσ
    refine hcont.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
      (fun t => ⟨by simpa using hσ, trivial⟩)
  have hint_a : VerticalIntegrable g a :=
    integrable_of_continuous_decay_sq hC (hcont_line a ⟨le_refl a, hab⟩)
      (fun t ht => hdecay a ⟨le_refl a, hab⟩ t ht)
  have hint_b : VerticalIntegrable g b :=
    integrable_of_continuous_decay_sq hC (hcont_line b ⟨hab, le_refl b⟩)
      (fun t ht => hdecay b ⟨hab, le_refl b⟩ t ht)
  have hlim_zero : Tendsto (fun T : ℝ => (C / (1 + T) ^ 2) * |b - a|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using (tendsto_const_nhds.div_atTop h1).mul_const |b - a|
  have htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [Set.uIoc_of_le hab] at hx
    have hT_abs : |T| = T := abs_of_nonneg (by linarith)
    have hdec := hdecay x ⟨hx.1.le, hx.2⟩ T (by rw [hT_abs]; exact hT)
    rwa [hT_abs] at hdec
  have hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [Set.uIoc_of_le hab] at hx
    have hT_abs : |-T| = T := by rw [abs_neg, abs_of_nonneg (by linarith)]
    have hdec := hdecay x ⟨hx.1.le, hx.2⟩ (-T) (by rw [hT_abs]; exact hT)
    rwa [hT_abs] at hdec
  exact verticalIntegral_eq_of_differentiableOn_strip hab hcont hhol hint_a hint_b htop hbot

end General

end Complex
