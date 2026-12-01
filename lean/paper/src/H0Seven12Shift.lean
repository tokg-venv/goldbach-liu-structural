import H0Seven12Zeta
import PNProdHol
import Mathlib

/-!
# Contour shift from `Re w = a` (`0 < a < 1`) to `Re w = 3/2` (step (d) of (7.12))

This module executes the contour shift of Li–Liu (7.12):

1. `Htilde0_one_eq_zero_PhiSix`: unconditional `(7.10)` (`H̃₀(1) = 0`) for any `PhiSix` weight
   (discharging the Fubini integrability hypotheses of `H0Seven12.Htilde0_one_eq_zero` via
   compact support).
2. `vertical_contour_shift`: general rectangular Cauchy theorem (`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`)
   plus `T → ∞` limit for any function holomorphic on `Re w > 0` with uniform `O((1+|t|)^{-2})`
   decay across `σ ∈ [a, b]`, `|t| ≥ 1`.
3. `differentiableOn_integrandSNExt`: removable singularity at `w = 1` of
   `w ↦ (𝔖(N) · ζ(w) · P_N(w)) · H̃₀(w)` via `riemannZeta_residue_one`, `H̃₀(1) = 0`, and
   `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`.
4. `contour_SN_Htilde0_shift_PhiSix`: shifts the single contour integral from `Re w = a`
   (for any `0 < a < 1`, in particular `a = 2σ`) across the removable singularity at `w = 1`
   to `Re w = 3/2`, and combines with `contour_SN_Htilde0_three_halves_PhiSix` (step (e)) to
   obtain the exact value `-c_φ · 𝔖(N)`.
-/

namespace BandCollapse

open MeasureTheory Filter
open scoped Topology BigOperators Complex

/-! ### Part 1: Unconditional `(7.10)` (`H̃₀(1) = 0`) for `PhiSix` -/

/-- Unconditional `(7.10)`: for any continuous weight supported in the open window `(1/3, 2/3)`,
`Htilde0 φ 1 = 0`. -/
theorem Htilde0_one_eq_zero_of_continuous_support {φ : ℝ → ℂ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Htilde0 φ 1 = 0 := by
  have hintC : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y))) := by
    let F : ℝ × ℝ → ℂ := fun p => φ p.2 * φ (p.2 + p.1)
    have hcont : Continuous F := by fun_prop
    have hK : IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
      have hclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
          p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
        have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
          isClosed_Icc.preimage continuous_snd
        have h2 : IsClosed {p : ℝ × ℝ | p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
          isClosed_Icc.preimage (continuous_snd.add continuous_fst)
        exact h1.inter h2
      have hsubset : {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
          p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} ⊆
          Set.Icc (-1 / 3 : ℝ) (1 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        rintro p ⟨hp2, hsum⟩
        refine ⟨?_, hp2⟩
        constructor <;> linarith [hp2.1, hp2.2, hsum.1, hsum.2]
      exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsubset
    have hsupp : Function.support F ⊆
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
          p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
      intro p hp
      rw [Function.mem_support] at hp
      change φ p.2 * φ (p.2 + p.1) ≠ 0 at hp
      rw [mul_ne_zero_iff] at hp
      have h2 := hφ p.2 hp.1
      have h1 := hφ (p.2 + p.1) hp.2
      exact ⟨⟨h2.1.le, h2.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK hsupp)
  have hintJ : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u))) := by
    let F : ℝ × ℝ → ℂ := fun p => φ p.2 * φ (p.1 - p.2)
    have hcont : Continuous F := by fun_prop
    have hK : IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
      have hclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
          p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
        have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
          isClosed_Icc.preimage continuous_snd
        have h2 : IsClosed {p : ℝ × ℝ | p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
          isClosed_Icc.preimage (continuous_fst.sub continuous_snd)
        exact h1.inter h2
      have hsubset : {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
          p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} ⊆
          Set.Icc (2 / 3 : ℝ) (4 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        rintro p ⟨hp2, hdiff⟩
        refine ⟨?_, hp2⟩
        constructor <;> linarith [hp2.1, hp2.2, hdiff.1, hdiff.2]
      exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsubset
    have hsupp : Function.support F ⊆
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
          p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
      intro p hp
      rw [Function.mem_support] at hp
      change φ p.2 * φ (p.1 - p.2) ≠ 0 at hp
      rw [mul_ne_zero_iff] at hp
      have h2 := hφ p.2 hp.1
      have h1 := hφ (p.1 - p.2) hp.2
      exact ⟨⟨h2.1.le, h2.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK hsupp)
  exact Htilde0_one_eq_zero hφ hintC hintJ
    (integrable_C0C_of_continuous_support hφc hφ)
    (integrable_J0C_of_continuous_support hφc hφ)

/-- Unconditional `(7.10)` at the `PhiSix` level: `Htilde0 φ 1 = 0`. -/
theorem Htilde0_one_eq_zero_PhiSix {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆) :
    Htilde0 φ 1 = 0 :=
  Htilde0_one_eq_zero_of_continuous_support (hPS.hcont 0 (by norm_num)) (hPS.hsupp 0 (by norm_num))

/-! ### Part 2: General vertical contour shift on `Re w > 0` -/

/-- Helper: a continuous function `h : ℝ → ℂ` satisfying `‖h t‖ ≤ C / (1 + |t|)²` for `|t| ≥ 1`
is integrable on `ℝ`. -/
private lemma integrable_of_continuous_decay_sq {h : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : Continuous h) (hdecay : ∀ t : ℝ, 1 ≤ |t| → ‖h t‖ ≤ C / (1 + |t|) ^ 2) :
    Integrable h := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  let K : ℝ := max (2 * max M 0) C
  have hKnn : 0 ≤ K := le_trans hC (le_max_right _ _)
  have hdom : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
  by_cases ht : 1 ≤ |t|
  · have hsq : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [sq_abs t, abs_nonneg t]
    have hpos1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < (1 + |t|) ^ 2 := by positivity
    calc ‖h t‖ ≤ C / (1 + |t|) ^ 2 := hdecay t ht
      _ = C * ((1 + |t|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ C * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left ((inv_le_inv₀ hpos2 hpos1).mpr hsq) hC
      _ ≤ K * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at ht
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have hht : ‖h t‖ ≤ max M 0 := le_trans (hM t hmem) (le_max_left M 0)
    have h1t : (1 : ℝ) + t ^ 2 ≤ 2 := by
      have htsq : t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t, ht]
      linarith
    have hinv : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
      (inv_le_inv₀ (by norm_num) (by positivity)).mpr h1t
    calc ‖h t‖ ≤ max M 0 := hht
      _ = (2 * max M 0) * (2 : ℝ)⁻¹ := by ring
      _ ≤ (2 * max M 0) * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ K * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Vertical contour shift for holomorphic functions on `Re w > 0`.**
If `g : ℂ → ℂ` is holomorphic on `{w : ℂ | 0 < w.re}` and satisfies
`‖g (σ + it)‖ ≤ C / (1 + |t|)²` uniformly for `σ ∈ [a, b]` and `|t| ≥ 1` (with `0 < a ≤ b`),
then `∫ t : ℝ, g (a + it) = ∫ t : ℝ, g (b + it)`. -/
theorem vertical_contour_shift {g : ℂ → ℂ} {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hhol : DifferentiableOn ℂ g {w : ℂ | 0 < w.re})
    (hdecay : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2) :
    (∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * Complex.I) := by
  have hcont_g : ContinuousOn g {w : ℂ | 0 < w.re} := hhol.continuousOn
  have hcont_line : ∀ σ : ℝ, 0 < σ →
      Continuous (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ
    refine hcont_g.comp_continuous (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun t => by simp [hσ])
  have hint_a : Integrable (fun t : ℝ => g ((a : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_of_continuous_decay_sq hC (hcont_line a ha)
      (fun t ht => hdecay a ⟨le_refl a, hab⟩ t ht)
  have hint_b : Integrable (fun t : ℝ => g ((b : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_of_continuous_decay_sq hC (hcont_line b (lt_of_lt_of_le ha hab))
      (fun t ht => hdecay b ⟨hab, le_refl b⟩ t ht)
  -- For every T ≥ 1, Cauchy's theorem on the rectangle [a, b] × [-T, T] relates
  -- the vertical difference to the horizontal segments.
  have hrect : ∀ T : ℝ, 1 ≤ T →
      Complex.I * ((∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I)))
      = (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    intro T hT
    set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
    have hzre : z.re = a := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = b := by simp [w]
    have hwim : w.im = T := by simp [w]
    have hsub_closed : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ {u : ℂ | 0 < u.re} := by
      intro u hu
      have hure : u.re ∈ Set.uIcc a b := by simpa [hzre, hwre] using hu.1
      rw [Set.uIcc_of_le hab] at hure
      exact lt_of_lt_of_le ha hure.1
    have hsub_open :
        (Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im)) ⊆
          {u : ℂ | 0 < u.re} := by
      intro u hu
      have hure : min a b < u.re := by simpa [hzre, hwre] using hu.1.1
      rw [min_eq_left hab] at hure
      exact lt_trans ha hure
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      g z w (hcont_g.mono hsub_closed) (hhol.mono hsub_open)
    simp only [hzre, hzim, hwre, hwim, smul_eq_mul, Complex.ofReal_neg] at hcauchy ⊢
    linear_combination hcauchy
  -- Horizontal edges tend to 0 as T → ∞.
  have hhoriz_top : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
          (C / (1 + T) ^ 2) * |b - a| := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
      rw [Set.uIoc_of_le hab] at hx
      have hT_abs : |T| = T := abs_of_nonneg (by linarith)
      have hdec := hdecay x ⟨hx.1.le, hx.2⟩ T (by rw [hT_abs]; exact hT)
      rwa [hT_abs] at hdec
    have hlim_rhs : Tendsto (fun T : ℝ => (C / (1 + T) ^ 2) * |b - a|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      have h2 : Tendsto (fun T : ℝ => C / (1 + T) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa using h2.mul_const |b - a|
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound hlim_rhs
  have hhoriz_bot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
          (C / (1 + T) ^ 2) * |b - a| := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
      rw [Set.uIoc_of_le hab] at hx
      have hT_abs : |-T| = T := by rw [abs_neg, abs_of_nonneg (by linarith)]
      have hdec := hdecay x ⟨hx.1.le, hx.2⟩ (-T) (by rw [hT_abs]; exact hT)
      rwa [hT_abs] at hdec
    have hlim_rhs : Tendsto (fun T : ℝ => (C / (1 + T) ^ 2) * |b - a|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      have h2 : Tendsto (fun T : ℝ => C / (1 + T) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa using h2.mul_const |b - a|
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound hlim_rhs
  -- Vertical sides tend to the full line integrals as T → ∞.
  have hvert_a : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have hvert_b : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have hlim_lhs : Tendsto (fun T : ℝ =>
      Complex.I * ((∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I))))
      atTop (𝓝 (Complex.I * ((∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I))))) :=
    (hvert_b.sub hvert_a).const_mul Complex.I
  have hlim_rhs : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    simpa using hhoriz_top.sub hhoriz_bot
  have hlim_lhs' : Tendsto (fun T : ℝ =>
      Complex.I * ((∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hzero : Complex.I * ((∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I))) = 0 :=
    tendsto_nhds_unique hlim_lhs hlim_lhs'
  have hdiff : (∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  exact (sub_eq_zero.mp hdiff).symm

/-! ### Part 3: Removable singularity at `w = 1` and contour shift for (7.12) -/

/-- The integrand `(𝔖(N) · ζ(w) · P_N(w)) · H̃₀(w)` of (7.12). -/
noncomputable def integrandSN (N : ℕ) (φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  ((singularSeries N : ℂ) * riemannZeta w * PNprod N w) * Htilde0 φ w

/-- The removable-singularity extension of `integrandSN` across `w = 1`, where the simple
pole of `ζ(w)` cancels the simple zero `H̃₀(1) = 0`. -/
noncomputable def integrandSNExt (N : ℕ) (φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  Function.update (integrandSN N φ) 1
    ((singularSeries N : ℂ) * PNprod N 1 * deriv (Htilde0 φ) 1) w

/-- **`integrandSNExt` is holomorphic on the entire right half-plane `Re w > 0`**,
for any `PhiSix` weight `φ`. -/
theorem differentiableOn_integrandSNExt (N : ℕ) {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆) :
    DifferentiableOn ℂ (integrandSNExt N φ) {w : ℂ | 0 < w.re} := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : U ∈ 𝓝 (1 : ℂ) := hU_open.mem_nhds (by simp [U])
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds]
  constructor
  · -- Holomorphic on U \ {1}
    intro w hw
    have hdiff : DifferentiableAt ℂ (integrandSN N φ) w := by
      unfold integrandSN
      have h1 : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw.2
      have h2 : DifferentiableAt ℂ (PNprod N) w := PNprod_differentiableAt hw.1
      have h3 : DifferentiableAt ℂ (Htilde0 φ) w := Htilde0_differentiableAt_PhiSix hPS hw.1
      exact (((differentiableAt_const _).mul h1).mul h2).mul h3
    have hev : integrandSNExt N φ =ᶠ[𝓝 w] integrandSN N φ := by
      filter_upwards [isOpen_ne.mem_nhds hw.2] with z hz
      exact Function.update_of_ne hz _ _
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  · -- Continuous at w = 1 via the punctured limit
    set L : ℂ := (singularSeries N : ℂ) * PNprod N 1 * deriv (Htilde0 φ) 1
    have hlim_PN : Tendsto (fun w : ℂ => (singularSeries N : ℂ) * PNprod N w)
        (𝓝[≠] (1 : ℂ)) (𝓝 ((singularSeries N : ℂ) * PNprod N 1)) := by
      have hc : ContinuousAt (fun w : ℂ => (singularSeries N : ℂ) * PNprod N w) 1 :=
        continuousAt_const.mul (PNprod_differentiableAt (N := N) (s := 1) (by norm_num)).continuousAt
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_zeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one
    have hlim_slope : Tendsto (slope (Htilde0 φ) 1) (𝓝[≠] (1 : ℂ)) (𝓝 (deriv (Htilde0 φ) 1)) :=
      hasDerivAt_iff_tendsto_slope.mp (Htilde0_differentiableAt_one_PhiSix hPS).hasDerivAt
    have hlim_prod : Tendsto
        (fun w : ℂ => ((singularSeries N : ℂ) * PNprod N w) * ((w - 1) * riemannZeta w) *
          slope (Htilde0 φ) 1 w)
        (𝓝[≠] (1 : ℂ)) (𝓝 L) := by
      have h := (hlim_PN.mul hlim_zeta).mul hlim_slope
      simpa [L, mul_one] using h
    have hlim_ext : Tendsto (integrandSNExt N φ) (𝓝[≠] (1 : ℂ)) (𝓝 L) := by
      refine hlim_prod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw1 : w ≠ 1 := hw
      have hwm1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      rw [integrandSNExt, Function.update_of_ne hw1]
      unfold integrandSN
      rw [slope_def_field, Htilde0_one_eq_zero_PhiSix hPS, sub_zero]
      field_simp [hwm1]
    -- Upgrade punctured limit to ContinuousAt at 1.
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hev := (Metric.tendsto_nhds.mp hlim_ext) ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with z hz
    by_cases hz1 : z = 1
    · subst hz1
      simp [integrandSNExt, hε]
    · have hL : integrandSNExt N φ 1 = L := by simp [integrandSNExt, L]
      rw [hL]
      exact hz hz1

/-- **Step (d) + (e) of (7.12), complete (`PhiSix` level):**
For any `N > 0`, any `C^6` symmetric weight `φ`, and any `a ∈ (0, 1)` (in particular `a = 2σ`
with `0 < σ < 1/2`), shifting the contour across the removable singularity at `w = 1` to
`Re w = 3/2` gives

  (1 / (2π)) ∫_t (𝔖(N) · ζ(a + it) · P_N(a + it)) · H̃₀(a + it) dt = -c_φ · 𝔖(N). -/
theorem contour_SN_Htilde0_shift_PhiSix {N : ℕ} (hN : 0 < N)
    {φ : ℝ → ℂ} {M₆ a : ℝ} (hPS : PhiSix φ M₆)
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) (ha0 : 0 < a) (ha1 : a < 1) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        ((singularSeries N : ℂ) *
          riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I) *
          PNprod N ((a : ℂ) + (t : ℂ) * Complex.I)) *
          Htilde0 φ ((a : ℂ) + (t : ℂ) * Complex.I)
      = -cphiC φ * (singularSeries N : ℂ) := by
  have hab : a ≤ (3 / 2 : ℝ) := by linarith
  obtain ⟨C, hCpos, hstrip⟩ := norm_SN_mul_Htilde0_strip_le N hPS ha0 hab
  have hdecay : ∀ σ ∈ Set.Icc a (3 / 2 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
      ‖integrandSNExt N φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2 := by
    intro σ hσ t ht
    have hne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro heq
      have := congrArg Complex.im heq
      simp at this
      rw [this, abs_zero] at ht
      linarith
    rw [integrandSNExt, Function.update_of_ne hne1]
    have h5 := hstrip σ hσ t ht
    have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
    exact le_trans h5 (div_le_div_of_nonneg_left hCpos.le (by positivity) hpow)
  have hshift := vertical_contour_shift ha0 hab hCpos.le
    (differentiableOn_integrandSNExt N hPS) hdecay
  have hleft_eq : ∀ t : ℝ,
      integrandSNExt N φ ((a : ℂ) + (t : ℂ) * Complex.I) =
        integrandSN N φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    refine Function.update_of_ne ?_ _ _
    intro heq
    have := congrArg Complex.re heq
    simp at this
    linarith
  have hright_eq : ∀ t : ℝ,
      integrandSNExt N φ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        integrandSN N φ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    refine Function.update_of_ne ?_ _ _
    intro heq
    have := congrArg Complex.re heq
    simp at this
    norm_num at this
  simp_rw [hleft_eq, hright_eq] at hshift
  change (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, integrandSN N φ ((a : ℂ) + (t : ℂ) * Complex.I) = _
  rw [hshift]
  exact contour_SN_Htilde0_three_halves_PhiSix hN hPS hφsym

end BandCollapse
