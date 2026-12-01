import H0Seven12
import Mathlib

/-!
# Inputs for step (e) of (7.12): Mellin inversion at integer points

Step (e) of the proof of (7.12) evaluates, on the line `Re w = 3/2`,

  (1/(2πi)) ∫_(3/2) k^(-w) H̃₀(w) dw = H₀(k),   k = 1, 2, ...

Mathlib's inverse Mellin transform (`mellinInv_mellin_eq`) gives this from continuity of
`H0C φ`, its Mellin convergence in `Re w > 0`, and vertical integrability of `H̃₀`.  This
module supplies the first two for a continuous window-supported weight `φ`:

* `continuous_C0C`, `continuous_J0C`, `continuous_H0C`: the convolutions are continuous
  (dominated convergence, with the sup bound as the dominating function);
* `mellinConvergent_H0C`: `H0C` is Mellin-convergent on `Re w > 0` (compact support and
  boundedness near `0`);
* `mellinInv_H0C_int`: the inversion identity at positive integers, with vertical
  integrability of `H̃₀` as an explicit hypothesis (supplied by the decay (7.9)).
-/

namespace BandCollapse

open MeasureTheory Filter
open scoped Topology BigOperators

/-- **`C0` is continuous** for a continuous weight bounded by `B` with integrable `‖φ‖`.
Dominated convergence with dominating function `u ↦ B ‖φ u‖` on `(0, ∞)`. -/
theorem continuous_C0C {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (_hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : Continuous (C0C φ) := by
  have hbound : Integrable (fun u : ℝ => B * ‖φ u‖) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hint.integrableOn.const_mul B
  have h := continuous_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (y u : ℝ) => φ u * φ (u + y)) (bound := fun u : ℝ => B * ‖φ u‖)
    (fun y => (hφc.mul (hφc.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (fun y => by
      filter_upwards with u
      rw [norm_mul]
      calc ‖φ u‖ * ‖φ (u + y)‖ ≤ ‖φ u‖ * B := mul_le_mul_of_nonneg_left (hB (u + y)) (norm_nonneg _)
        _ = B * ‖φ u‖ := mul_comm _ _)
    hbound
    (Eventually.of_forall (fun u => continuous_const.mul
      (hφc.comp (continuous_const.add continuous_id))))
  have heq : (fun y : ℝ => ∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y)) = C0C φ := by
    funext y
    rfl
  rwa [heq] at h

/-- **Pointwise formula for `J0` over the full half-line.**  For a window-supported `φ`,
`J0 φ y = ∫_0^∞ φ u φ (y - u) du`: beyond `u = y` the second factor vanishes. -/
theorem J0C_eq_Ioi {φ : ℝ → ℂ}
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    J0C φ y = ∫ u in Set.Ioi (0 : ℝ), φ u * φ (y - u) := by
  unfold J0C
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc (0 : ℝ) y)
    (t := Set.Ioi (0 : ℝ)) measurableSet_Ioi ?_ ?_).symm
  · intro u hu
    exact hu.1
  · intro u hu
    have hu1 : (0 : ℝ) < u := hu.1
    have hu2 : u ∉ Set.Ioc (0 : ℝ) y := hu.2
    have huy : y < u := by
      by_contra h
      exact hu2 ⟨hu1, le_of_not_gt h⟩
    have hphi : φ (y - u) = 0 := by
      by_contra hne
      have := hφ (y - u) hne
      linarith [this.1]
    rw [hphi, mul_zero]

/-- **`J0` is continuous** for a window-supported continuous bounded weight. -/
theorem continuous_J0C {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (_hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : Continuous (J0C φ) := by
  have hbound : Integrable (fun u : ℝ => B * ‖φ u‖) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hint.integrableOn.const_mul B
  have h := continuous_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (y u : ℝ) => φ u * φ (y - u)) (bound := fun u : ℝ => B * ‖φ u‖)
    (fun y => (hφc.mul (hφc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun y => by
      filter_upwards with u
      rw [norm_mul]
      calc ‖φ u‖ * ‖φ (y - u)‖ ≤ ‖φ u‖ * B := mul_le_mul_of_nonneg_left (hB (y - u)) (norm_nonneg _)
        _ = B * ‖φ u‖ := mul_comm _ _)
    hbound
    (Eventually.of_forall (fun u => continuous_const.mul
      (hφc.comp (continuous_id.sub continuous_const))))
  rw [show J0C φ = fun y : ℝ => ∫ u in Set.Ioi (0 : ℝ), φ u * φ (y - u) from
    funext (J0C_eq_Ioi hφ)]
  exact h

/-- **`H0 = 2 C0 - J0` is continuous.** -/
theorem continuous_H0C {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : Continuous (H0C φ) := by
  unfold H0C
  exact ((continuous_C0C hφc hB hBnn hint).const_mul 2).sub
    (continuous_J0C hφc hφ hB hBnn hint)

/-- **`H0C` is Mellin-convergent on `Re w > 0`.** -/
theorem mellinConvergent_H0C {φ : ℝ → ℂ} {B : ℝ} {w : ℂ} (hw : 0 < w.re)
    (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖)) : MellinConvergent (H0C φ) w := by
  refine mellinConvergent_of_isBigO_rpow (a := w.re + 1) (b := 0)
    (((continuous_H0C hφc hφ hB hBnn hint)).locallyIntegrable.locallyIntegrableOn
      (Set.Ioi (0 : ℝ))) ?_ ?_ ?_ hw
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (4 / 3 : ℝ)] with y hy
    rw [H0C_eq_zero_of_gt hφ hy, norm_zero, one_mul]
    exact norm_nonneg _
  · linarith
  · refine Asymptotics.IsBigO.of_bound
      (max (2 * (B * ∫ u : ℝ, ‖φ u‖) + B ^ 2 * (4 / 3)) 0) ?_
    filter_upwards with y
    rw [show (-(0 : ℝ)) = 0 by norm_num, Real.rpow_zero, norm_one, mul_one]
    exact le_trans (norm_H0C_le hφc hB hBnn hφ hint y) (le_max_left _ _)

/-- **Mellin inversion for `H̃₀` at positive integers.**  On any vertical line `Re w = σ > 0`,
`mellinInv σ H̃₀ k = H0(k)` for `k ≥ 1`, given vertical integrability of `H̃₀` (supplied
by the decay estimate (7.9)). -/
theorem mellinInv_H0C_int {φ : ℝ → ℂ} {B : ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖))
    (hvert : Complex.VerticalIntegrable (Htilde0 φ) σ)
    (k : ℕ) (hk : 1 ≤ k) :
    mellinInv σ (Htilde0 φ) (k : ℝ) = H0C φ (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hconv : MellinConvergent (H0C φ) (σ : ℂ) := by
    refine mellinConvergent_H0C (w := (σ : ℂ)) ?_ hφc hφ hB hBnn hint
    simpa using hσ
  have h := mellinInv_mellin_eq σ (H0C φ) hkR hconv hvert
    ((continuous_H0C hφc hφ hB hBnn hint)).continuousAt
  exact h

/-- The preceding identity in expanded contour form. -/
theorem contour_H0C_int {φ : ℝ → ℂ} {B : ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hint : Integrable (fun u : ℝ => ‖φ u‖))
    (hvert : Complex.VerticalIntegrable (Htilde0 φ) σ)
    (k : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I))) • Htilde0 φ (σ + (t : ℂ) * Complex.I)
      = H0C φ (k : ℝ) := by
  have h := mellinInv_H0C_int hσ hφc hφ hB hBnn hint hvert k hk
  simpa only [mellinInv] using h

/-- **`t ↦ Htilde0 φ (σ + it)` is continuous** on every vertical line `σ > 0` for a `C^6`
model weight `φ`, since `Htilde0 φ` is holomorphic on `Re w > 0`. -/
theorem continuous_Htilde0_vertical_PhiSix {φ : ℝ → ℂ} {M₆ σ : ℝ} (hPS : PhiSix φ M₆)
    (hσ : 0 < σ) :
    Continuous (fun t : ℝ => Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have hw : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simp [hσ]
  have hd : DifferentiableAt ℂ (Htilde0 φ) ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    Htilde0_differentiableAt_PhiSix hPS hw
  have hline : ContinuousAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * Complex.I) t :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  exact ContinuousAt.comp (g := Htilde0 φ)
    (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * Complex.I) hd.continuousAt hline

/-- **Vertical integrability of `Htilde0 φ` on any line `Re w = σ > 0`** for a `C^6` model
weight `φ`.  This discharges the `hvert` hypothesis of `mellinInv_H0C_int` using the
six-fold decay (7.9) (`norm_Htilde0_decay_six`). -/
theorem verticalIntegrable_Htilde0_PhiSix {φ : ℝ → ℂ} {M₆ σ : ℝ} (hPS : PhiSix φ M₆)
    (hσ : 0 < σ) :
    Complex.VerticalIntegrable (Htilde0 φ) σ := by
  obtain ⟨C, hCpos, hdecay⟩ := norm_Htilde0_decay_six hPS hσ (le_refl σ)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)) volume :=
    (continuous_Htilde0_vertical_PhiSix hPS hσ).aestronglyMeasurable
  have hg : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  refine hg.mono' hmeas (Eventually.of_forall (fun t => ?_))
  have hdec := hdecay σ ⟨le_refl σ, le_refl σ⟩ t
  have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hsq : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 6 :=
    pow_le_pow_right₀ h1 (by norm_num)
  have hden : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 6 := le_trans hsq hpow
  have hpos1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hpos6 : (0 : ℝ) < (1 + |t|) ^ 6 := by positivity
  calc ‖Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C / (1 + |t|) ^ 6 := hdec
    _ = C * ((1 + |t|) ^ 6)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ C * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left ((inv_le_inv₀ hpos6 hpos1).mpr hden) hCpos.le

/-- **Step (e) of (7.12), `PhiSix` level:** for any `C^6` symmetric weight `φ`, any `σ > 0`,
and any positive integer `k`, the inverse Mellin transform of `Htilde0 φ` at `k` equals
`-c_φ` when `k = 1` and `0` when `k ≥ 2`. -/
theorem mellinInv_H0C_int_PhiSix {φ : ℝ → ℂ} {M₆ σ : ℝ} (hPS : PhiSix φ M₆)
    (hσ : 0 < σ) (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) (k : ℕ) (hk : 1 ≤ k) :
    mellinInv σ (Htilde0 φ) (k : ℝ) = if k = 1 then -cphiC φ else 0 := by
  have hφc : Continuous φ := hPS.hcont 0 (by norm_num)
  have hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := hPS.hsupp 0 (by norm_num)
  obtain ⟨B, hB⟩ := exists_bound_of_continuous_of_support_subset hφc hφ
  have hinv := mellinInv_H0C_int hσ hφc hφ
    (fun u => le_trans (hB u) (le_max_left _ _)) (le_max_right _ _)
    (integrable_norm_of_continuous_support hφc hφ)
    (verticalIntegrable_Htilde0_PhiSix hPS hσ) k hk
  rw [hinv]
  exact H0C_natCast_eq hφ hφsym k hk

/-- **Step (e) of (7.12) in expanded contour form (`PhiSix` level).** -/
theorem contour_H0C_int_PhiSix {φ : ℝ → ℂ} {M₆ σ : ℝ} (hPS : PhiSix φ M₆)
    (hσ : 0 < σ) (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) (k : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I))) • Htilde0 φ (σ + (t : ℂ) * Complex.I)
      = if k = 1 then -cphiC φ else 0 := by
  have h := mellinInv_H0C_int_PhiSix hPS hσ hφsym k hk
  simpa only [mellinInv] using h

/-- **Step (e) of (7.12) on the line `Re w = 3/2`.** -/
theorem contour_H0C_int_three_halves_PhiSix {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆)
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) (k : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (((k : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) + (t : ℂ) * Complex.I))) •
          Htilde0 φ ((3 / 2 : ℝ) + (t : ℂ) * Complex.I)
      = if k = 1 then -cphiC φ else 0 :=
  contour_H0C_int_PhiSix hPS (by norm_num : (0 : ℝ) < 3 / 2) hφsym k hk

/-- **Term-by-term Mellin inversion of a Dirichlet series against `Htilde0` on `Re w = σ > 0`.**
If `a 0 = 0` and `∑ ‖a k‖ k^(-σ)` converges, then integrating
`(∑' k, a k · k^(-w)) · H̃₀(w)` along `Re w = σ` picks off only the `k = 1` term:
`(1/(2π)) ∫_t (∑' k, a k k^{-(σ+it)}) H̃₀(σ+it) dt = -c_φ · a 1`.

Applying this at `σ = 3/2` with `a k = 𝔖(kN)` (for `k ≥ 1`) gives the right-hand side
`-c_φ 𝔖(N)` of (7.12)/(7.6). -/
theorem contour_dirichlet_Htilde0_PhiSix {φ : ℝ → ℂ} {M₆ σ : ℝ} (hPS : PhiSix φ M₆)
    (hσ : 0 < σ) (hφsym : ∀ u : ℝ, φ u = φ (1 - u))
    {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hasum : Summable (fun k : ℕ => ‖a k‖ * (k : ℝ) ^ (-σ))) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (∑' k : ℕ, a k * (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) *
          Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      = -cphiC φ * a 1 := by
  have hvert : Integrable (fun t : ℝ => Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    verticalIntegrable_Htilde0_PhiSix hPS hσ
  have hcontH : Continuous (fun t : ℝ => Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_Htilde0_vertical_PhiSix hPS hσ
  have hsummable_t : ∀ t : ℝ,
      Summable (fun k : ℕ => a k * (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) := by
    intro t
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖a k‖ * (k : ℝ) ^ (-σ)) hasum (fun k => ?_)
    by_cases hk : k = 0
    · subst hk
      simp [ha0]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
      have hre : (-(σ + (t : ℂ) * Complex.I)).re = -σ := by simp
      rw [hre]
  have hdist : ∀ t : ℝ,
      (∑' k : ℕ, a k * (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) *
          Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        = ∑' k : ℕ, (a k * (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) *
            Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    exact ((hsummable_t t).tsum_mul_right _).symm
  simp_rw [hdist]
  let f : ℕ → ℝ → ℂ := fun k t =>
    (a k * (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) *
      Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) volume := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have : f 0 = fun _ => 0 := by
        funext t
        simp [f, ha0]
      rw [this]
      exact aestronglyMeasurable_const
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hkne : ((k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
      have hcpow : Continuous (fun t : ℝ =>
          (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) := by
        have h1 : Continuous (fun t : ℝ => -((σ : ℂ) + (t : ℂ) * Complex.I)) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
        have heq : (fun t : ℝ => (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)))) =
            fun t : ℝ => Complex.exp (Complex.log ((k : ℝ) : ℂ) * (-((σ : ℂ) + (t : ℂ) * Complex.I))) := by
          funext t
          rw [Complex.cpow_def_of_ne_zero hkne]
        rw [heq]
        exact Complex.continuous_exp.comp (continuous_const.mul h1)
      exact ((continuous_const.mul hcpow).mul hcontH).aestronglyMeasurable
  have hnorm_eq : ∀ k : ℕ, ∀ t : ℝ,
      ‖f k t‖ = (‖a k‖ * (k : ℝ) ^ (-σ)) * ‖Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro k t
    by_cases hk : k = 0
    · subst hk
      simp [f, ha0]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      simp only [f, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
      have hre : (-(σ + (t : ℂ) * Complex.I)).re = -σ := by simp
      rw [hre]
  have hf_sum : (∑' k : ℕ, ∫⁻ t : ℝ, ‖f k t‖ₑ) ≠ ⊤ := by
    have hterm : ∀ k : ℕ,
        ∫⁻ t : ℝ, ‖f k t‖ₑ
          = ENNReal.ofReal (‖a k‖ * (k : ℝ) ^ (-σ)) *
              ∫⁻ t : ℝ, ‖Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ₑ := by
      intro k
      have hpt : ∀ t : ℝ,
          ‖f k t‖ₑ = ENNReal.ofReal (‖a k‖ * (k : ℝ) ^ (-σ)) *
            ‖Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ₑ := by
        intro t
        rw [← ofReal_norm, hnorm_eq k t,
          ENNReal.ofReal_mul (by positivity), ofReal_norm]
      simp_rw [hpt]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hvert.2.ne
    have hle : (∑' k : ℕ, ENNReal.ofReal (‖a k‖ * (k : ℝ) ^ (-σ)))
        = ENNReal.ofReal (∑' k : ℕ, ‖a k‖ * (k : ℝ) ^ (-σ)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hasum).symm
    rw [hle]
    exact ENNReal.ofReal_ne_top
  change (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, ∑' k : ℕ, f k t = -cphiC φ * a 1
  rw [integral_tsum hf_meas hf_sum]
  have hterm_int : ∀ k : ℕ,
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, f k t =
        a k * (if k = 1 then -cphiC φ else 0) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have h0 : f 0 = fun _ => 0 := by
        funext t
        simp [f, ha0]
      rw [h0, integral_zero, smul_zero, ha0, zero_mul]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hpull : ∫ t : ℝ, f k t =
          a k * ∫ t : ℝ,
            (((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I))) •
              Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        have hrew : f k = fun t : ℝ => a k * ((((k : ℝ) : ℂ) ^ (-(σ + (t : ℂ) * Complex.I))) •
            Htilde0 φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
          funext t
          simp only [f, smul_eq_mul, mul_assoc]
        rw [hrew, integral_const_mul]
      rw [hpull, ← mul_smul_comm, contour_H0C_int_PhiSix hPS hσ hφsym k hk1]
  have hsmul : (1 / (2 * Real.pi) : ℝ) • ∑' k : ℕ, ∫ t : ℝ, f k t
      = ∑' k : ℕ, (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, f k t := by
    exact (tsum_const_smul'' (1 / (2 * Real.pi) : ℝ)).symm
  rw [hsmul]
  simp_rw [hterm_int]
  rw [tsum_eq_single 1]
  · simp [mul_comm]
  · intro k hk
    simp [hk]

/-- **Vertical integrability of `Htilde0 (H0Weight Φ)` on `Re w = σ > 0`** at the `Φ` level. -/
theorem verticalIntegrable_Htilde0_of_Phi (Φ : ℝ → ℂ) {r σ : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ) (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) :
    Complex.VerticalIntegrable (Htilde0 (H0Weight Φ)) σ := by
  obtain ⟨M₆, hPS⟩ := PhiSix_H0Weight hr hr2 hΦ hsupp
  exact verticalIntegrable_Htilde0_PhiSix hPS hσ

end BandCollapse