/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixRegularized
import BandVanishingReal

set_option autoImplicit false

/-! # The single-scale and damped quadratic forms of Appendix K -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace BandCollapse

/-- The single-scale kernel is the signed sum of the three Euler integrals in
Appendix K. -/
theorem Kminus_scale_eq_euler_integrals {s z : ℂ} {A : ℝ} (hA : 0 < A) :
    (A : ℂ) ^ (-(s + z)) * Kminus s z =
      (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (-(1 / 2) - s) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2) - z)) +
      (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (-(1 / 2) - z) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2) - s)) -
      (∫ x in Set.Ioo (0 : ℝ) A,
        (x : ℂ) ^ (-(1 / 2) - s) * ((A : ℂ) - x) ^ (-(1 / 2) - z)) := by
  rw [beta_identity_first_improper hA, beta_identity_second_improper hA,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hA.le,
    beta_identity_third hA]
  unfold Kminus Beta
  ring

private theorem scaled_beta_integral_ne_zero {u v w : ℂ} {A : ℝ}
    (hA : 0 < A) (hu : 0 < u.re) (hv : 0 < v.re) :
    (A : ℂ) ^ w * Complex.betaIntegral u v ≠ 0 := by
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hAC))
    (div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hu)
      (Complex.Gamma_ne_zero_of_re_pos hv)) (Complex.Gamma_ne_zero_of_re_pos (add_pos hu hv)))

/-- The first Euler kernel is absolutely integrable in the common contour strip. -/
theorem integrableOn_Kminus_first {s z : ℂ} {A : ℝ} (hA : 0 < A)
    (hs : s.re < 1 / 2) (hsz : 0 < (s + z).re) :
    IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (-(1 / 2) - s) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2) - z)) (Set.Ioi 0) := by
  by_contra h
  have hu : 0 < ((1 / 2 : ℂ) - s).re := by simpa using sub_pos.mpr hs
  have hne := scaled_beta_integral_ne_zero (w := -(s + z)) hA hu hsz
  rw [← beta_identity_first_improper hA] at hne
  exact hne (integral_undef h)

/-- The second Euler kernel interchanges the two contour parameters. -/
theorem integrableOn_Kminus_second {s z : ℂ} {A : ℝ} (hA : 0 < A)
    (hz : z.re < 1 / 2) (hsz : 0 < (s + z).re) :
    IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (-(1 / 2) - z) * ((x + A : ℝ) : ℂ) ^ (-(1 / 2) - s)) (Set.Ioi 0) :=
  integrableOn_Kminus_first hA hz (by simpa only [add_comm] using hsz)

/-- The third Euler kernel is absolutely integrable between its two endpoints. -/
theorem integrableOn_Kminus_third {s z : ℂ} {A : ℝ} (hA : 0 < A)
    (hs : s.re < 1 / 2) (hz : z.re < 1 / 2) :
    IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (-(1 / 2) - s) * ((A : ℂ) - x) ^ (-(1 / 2) - z)) (Set.Ioo 0 A) := by
  by_contra h
  have hu : 0 < ((1 / 2 : ℂ) - s).re := by simpa using sub_pos.mpr hs
  have hv : 0 < ((1 / 2 : ℂ) - z).re := by simpa using sub_pos.mpr hz
  have hne := scaled_beta_integral_ne_zero (w := -(s + z)) hA hu hv
  rw [← beta_identity_third hA, intervalIntegral.integral_of_le hA.le,
    integral_Ioc_eq_integral_Ioo] at hne
  exact hne (integral_undef h)

/-- The paper's profile in the angular-frequency convention, from the
density used to define the holomorphic band test. -/
noncomputable def appendixProfileOfDensity (Ψ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  Ψ (ξ / (2 * Real.pi)) / (Real.sqrt (2 * Real.pi) : ℂ)

/-- Smooth band data needed by the K block: one Fourier density and its restrictions
to the two contour lines. The density and both restrictions can be complex-valued. -/
structure AppendixBand (α β Ξ : ℝ) (Ψ : ℝ → ℂ) (h : ContourFun) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ
  compact : HasCompactSupport Ψ
  nonnegXi : 0 ≤ Ξ
  support : ∀ ξ, bandRadius Ξ < |ξ| → Ψ ξ = 0
  lineα : h.1 = fun t => holBand Ψ (onLine α t)
  lineβ : h.2 = fun t => holBand Ψ (onLine β t)

/-- Restrict the full P/D/K contour data to the Fourier data of the K block. -/
theorem appendixBand_of_bandContour {M : ℕ} {α β c C₂ C₄ K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : BandContour M α β c C₂ C₄ K Ξ Ψ h) : AppendixBand α β Ξ Ψ h :=
  ⟨B.smooth, B.compact, B.nonnegXi, B.support, B.lineα, B.lineβ⟩

theorem appendixBand_continuous_line1 {α β Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : AppendixBand α β Ξ Ψ h) : Continuous h.1 := by
  rw [B.lineα]
  exact (continuous_iff_continuousAt.mpr fun z => (holBand_differentiableAt B.compact B.smooth z).continuousAt).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

theorem appendixBand_continuous_line2 {α β Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : AppendixBand α β Ξ Ψ h) : Continuous h.2 := by
  rw [B.lineβ]
  exact (continuous_iff_continuousAt.mpr fun z => (holBand_differentiableAt B.compact B.smooth z).continuousAt).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

/-- The rescaled density of a band contour is an Appendix K profile. -/
theorem appendixProfile_of_appendixBand {α β Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h) :
    AppendixProfile Ξ (appendixProfileOfDensity Ψ) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hzero (ξ : ℝ) (hξ : Ξ < |ξ|) : appendixProfileOfDensity Ψ ξ = 0 := by
    have hrescaled : bandRadius Ξ < |ξ / (2 * Real.pi)| := by
      rw [bandRadius, abs_div, abs_of_pos hπ]
      exact div_lt_div_of_pos_right hξ hπ
    simp [appendixProfileOfDensity, B.support _ hrescaled]
  refine ⟨(B.smooth.comp (contDiff_id.div_const _)).div_const _, ?_, hzero⟩
  have hs : Function.support (appendixProfileOfDensity Ψ) ⊆ Set.Icc (-Ξ) Ξ := by
    intro ξ hξ
    have hx : appendixProfileOfDensity Ψ ξ ≠ 0 := hξ
    exact abs_le.mp (le_of_not_gt fun hlt => hx (hzero ξ hlt))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

open scoped FourierTransform SchwartzMap in
private theorem lineFourier_holBand {Ψ : ℝ → ℂ}
    (hc : HasCompactSupport Ψ) (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ) (σ ξ : ℝ) :
    lineFourier (fun t : ℝ => holBand Ψ (onLine σ t)) ξ =
      holBandDensity Ψ σ (ξ / (2 * Real.pi)) := by
  let φ : 𝓢(ℝ, ℂ) := (hasCompactSupport_holBandDensity hc σ).toSchwartzMap
    (contDiff_holBandDensity hs σ)
  have heq : (fun t : ℝ => holBand Ψ (onLine σ t)) = ⇑(𝓕⁻ φ : 𝓢(ℝ, ℂ)) := by
    funext t
    rw [onLine, holBand_line_eq_fourierInv, SchwartzMap.fourierInv_coe]
    rfl
  rw [heq, lineFourier_fourierInv]
  rfl

private theorem lineFourier_reflect (g : ℝ → ℂ) (ξ : ℝ) :
    lineFourier (fun t => g (-t)) ξ = lineFourier g (-ξ) := by
  unfold lineFourier
  calc
    _ = ∫ t : ℝ, g (-(-t)) * Complex.exp (-(Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ))) :=
      (integral_neg_eq_self
        (fun t : ℝ => g (-t) * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))) volume).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [neg_neg, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem integral_reflected_Ioi {f : ℝ → ℂ} (a : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), f (a - u)) = ∫ ξ in Set.Iic a, f ξ := by
  let shift : ℝ → ℝ := fun u => a - u
  have hderiv (u : ℝ) :
      HasDerivWithinAt shift (-1 : ℝ) (Set.Ioi 0) u := by
    exact ((hasDerivAt_id' u).const_sub a).hasDerivWithinAt
  have hinj : Set.InjOn shift (Set.Ioi 0) := by
    intro x _ y _ hxy
    change a - x = a - y at hxy
    linarith
  have himage : shift '' Set.Ioi 0 = Set.Iio a := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : 0 < u := hu
      exact sub_lt_self a hu'
    · intro hy
      exact ⟨a - y, Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hy)), by simp [shift]⟩
  rw [integral_Iic_eq_integral_Iio, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun u _ => hderiv u) hinj]
  simp [shift]

private theorem integral_profile_clip {Ξ σ y : ℝ} {Ψ : ℝ → ℂ}
    (hband : ∀ ξ : ℝ, bandRadius Ξ < |ξ| → Ψ ξ = 0) :
    (∫ ξ in Set.Iic y, Ψ (ξ / (2 * Real.pi)) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) =
      ∫ ξ in Set.Icc (-Ξ) (min Ξ y),
        Ψ (ξ / (2 * Real.pi)) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ) := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    (fun ξ hξ => hξ.2.trans (min_le_right _ _)) ?_
  intro ξ hξ
  have habs : Ξ < |ξ| := by
    by_contra! hle
    have hbounds := abs_le.mp hle
    exact hξ.2 ⟨hbounds.1, le_min hbounds.2 hξ.1⟩
  have hπ : 0 < 2 * Real.pi := by positivity
  have hzero : Ψ (ξ / (2 * Real.pi)) = 0 := by
    apply hband
    rw [bandRadius, abs_div, abs_of_pos hπ]
    exact div_lt_div_of_pos_right habs hπ
  rw [hzero, zero_mul]

/-- The conjugate-kernel line integral at a positive scale equals the clipped
profile primitive on that line. -/
theorem KlineReal_holBand_eq_profile {Ξ σ x : ℝ} {Ψ : ℝ → ℂ}
    (hσ : -1 < σ) (hx : 0 < x)
    (hc : HasCompactSupport Ψ) (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hband : ∀ ξ : ℝ, bandRadius Ξ < |ξ| → Ψ ξ = 0) :
    (∫ t : ℝ, (x : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * holBand Ψ (onLine σ t) /
      (1 + starRingEnd ℂ (onLine σ t))) =
      (x : ℂ) * ∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
        Ψ (ξ / (2 * Real.pi)) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ) := by
  let g : ℝ → ℂ := fun t => holBand Ψ (onLine σ t)
  have hg : Integrable g := holBand_integrable_line hc hs σ
  have hreflection (t : ℝ) : starRingEnd ℂ (onLine σ (-t)) = onLine σ t := by
    simp [onLine, map_mul, map_add]
  have hweight : (∫ t : ℝ, (x : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t /
      (1 + starRingEnd ℂ (onLine σ t))) =
      (x : ℂ) ^ (-(σ : ℂ)) * ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ))) *
          holBandDensity Ψ σ ((-(Real.log x + u)) / (2 * Real.pi)) := by
    rw [← integral_neg_eq_self (fun t : ℝ =>
      (x : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t / (1 + starRingEnd ℂ (onLine σ t))) volume]
    simp only [hreflection]
    simp only [onLine, ← add_assoc]
    rw [Hweighted_real_eq_laplace hσ hx hg.comp_neg]
    simp_rw [lineFourier_reflect, show g = fun t => holBand Ψ (onLine σ t) from rfl,
      lineFourier_holBand hc hs]
  change (∫ t : ℝ, (x : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t /
      (1 + starRingEnd ℂ (onLine σ t))) = _
  rw [hweight, ← integral_profile_clip hband, ← integral_reflected_Ioi]
  simp only [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  unfold holBandDensity
  rw [show -Real.log x - u = -(Real.log x + u) by ring]
  rw [beta_ofReal_cpow_eq_exp hx, beta_ofReal_eq_exp_log hx]
  simp only [Complex.ofReal_exp]
  have hphase :
      Complex.exp (↑(Real.log x) * -(σ : ℂ)) *
        Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * (↑(-(Real.log x + u) / (2 * Real.pi)) : ℂ) * (σ : ℂ)) =
      Complex.exp ↑(Real.log x) *
        Complex.exp (↑((1 + 2 * σ) * (-(Real.log x + u))) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    <;> ring
  linear_combination Ψ (-(Real.log x + u) / (2 * Real.pi)) * hphase

/-- The K-block line functional at a positive real scale. -/
noncomputable def KscaleLine (σ : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, (x : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t /
    (1 + starRingEnd ℂ (onLine σ t))

/-- The two line integrals give the single-scale L⁺ of the Appendix K profile. -/
theorem KscaleLine_sum_eq_Lplus {α β Ξ x : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : -1 < α) (hβ : -1 < β) (hαβ : α ≠ β) (hx : 0 < x) :
    KscaleLine α h.1 x + KscaleLine β h.2 x =
      Lplus Ξ α β (appendixProfileOfDensity Ψ) x := by
  have hlineα : h.1 = fun t => holBand Ψ (onLine α t) := B.lineα
  have hlineβ : h.2 = fun t => holBand Ψ (onLine β t) := B.lineβ
  unfold KscaleLine
  rw [hlineα, hlineβ, KlineReal_holBand_eq_profile hα hx B.compact B.smooth B.support,
    KlineReal_holBand_eq_profile hβ hx B.compact B.smooth B.support]
  unfold Lplus
  rw [Finset.sum_pair hαβ]
  let C : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
  have hC : C ≠ 0 := by
    dsimp [C]
    exact_mod_cast (show Real.sqrt (2 * Real.pi) ≠ 0 by positivity)
  have hnormalize (σ ξ : ℝ) : appendixProfileOfDensity Ψ ξ *
      (Real.exp ((1 + 2 * σ) * ξ) : ℂ) =
      C⁻¹ * (Ψ (ξ / (2 * Real.pi)) * (Real.exp ((1 + 2 * σ) * ξ) : ℂ)) := by
    unfold appendixProfileOfDensity
    change Ψ (ξ / (2 * Real.pi)) / C * _ = _
    rw [div_eq_mul_inv]
    ring
  simp_rw [hnormalize, integral_const_mul]
  change _ = C * _ * _
  rw [← mul_add (x : ℂ), ← mul_add C⁻¹, ← mul_assoc,
    mul_right_comm C (x : ℂ) C⁻¹, mul_inv_cancel₀ hC, one_mul]

private theorem measurable_cpow_pair {T : Type*} [MeasurableSpace T] {f g : T → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun t => f t ^ g t) := by
  simp_rw [Complex.cpow_def]
  exact (measurable_const.ite (measurableSet_eq_fun hg measurable_const) measurable_const).ite
    (measurableSet_eq_fun hf measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

private noncomputable def KscaleIntegrand (σ : ℝ) (g : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (x : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t / (1 + starRingEnd ℂ (onLine σ t))

private theorem measurable_KscaleIntegrand {σ : ℝ} {g : ℝ → ℂ} (hg : Measurable g) :
    Measurable (Function.uncurry (KscaleIntegrand σ g)) := by
  have hc : Continuous (fun t : ℝ => starRingEnd ℂ (onLine σ t)) :=
    Complex.continuous_conj.comp (by unfold onLine; fun_prop)
  have hm : Measurable (fun t : ℝ × ℝ => starRingEnd ℂ (onLine σ t.2)) :=
    hc.measurable.comp measurable_snd
  exact ((measurable_cpow_pair
    (Complex.continuous_ofReal.measurable.comp measurable_fst) hm.neg).mul
      (hg.comp measurable_snd)).div (measurable_const.add hm)

private theorem norm_KscaleIntegrand_le {σ x : ℝ} {g : ℝ → ℂ}
    (hσ : 0 ≤ σ) (hx : 0 < x) (t : ℝ) :
    ‖KscaleIntegrand σ g x t‖ ≤ x ^ (-σ) * ‖g t‖ := by
  have hd : 1 ≤ ‖(1 : ℂ) + starRingEnd ℂ (onLine σ t)‖ := calc
    1 ≤ 1 + σ := by linarith
    _ = ((1 : ℂ) + starRingEnd ℂ (onLine σ t)).re := by simp [onLine]
    _ ≤ _ := Complex.re_le_norm _
  have hre : (-(starRingEnd ℂ (onLine σ t))).re = -σ := by simp [onLine]
  rw [KscaleIntegrand, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  exact div_le_self (mul_nonneg (Real.rpow_nonneg hx.le _) (norm_nonneg _)) hd

private theorem integrable_Euler_line_pair {μ : Measure ℝ} [SFinite μ]
    {U V : ℝ → ℝ} {σ τ : ℝ} {g j : ℝ → ℂ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hU : Measurable U) (hV : Measurable V)
    (hgm : Measurable g) (hjm : Measurable j) (hg : Integrable g) (hj : Integrable j)
    (hpos : ∀ᵐ a ∂μ, 0 < U a ∧ 0 < V a)
    (hpow : Integrable (fun a => U a ^ (-(1 / 2 : ℝ) - σ) *
      V a ^ (-(1 / 2 : ℝ) - τ)) μ) :
    Integrable (fun p : ℝ × (ℝ × ℝ) =>
      ((U p.1 : ℂ) ^ (-(1 / 2 : ℂ)) * (V p.1 : ℂ) ^ (-(1 / 2 : ℂ))) *
        (starRingEnd ℂ (KscaleIntegrand σ g (U p.1) p.2.1) *
          KscaleIntegrand τ j (V p.1) p.2.2)) (μ.prod ((volume : Measure ℝ).prod volume)) := by
  refine (hpow.mul_prod (hg.norm.mul_prod hj.norm)).mono' ?_ ?_
  · have hUf : Measurable (fun p : ℝ × (ℝ × ℝ) => U p.1) := hU.comp measurable_fst
    have hVf : Measurable (fun p : ℝ × (ℝ × ℝ) => V p.1) := hV.comp measurable_fst
    have hUe := measurable_cpow_pair (Complex.continuous_ofReal.measurable.comp hUf)
      (measurable_const (a := (-(1 / 2 : ℂ))))
    have hVe := measurable_cpow_pair (Complex.continuous_ofReal.measurable.comp hVf)
      (measurable_const (a := (-(1 / 2 : ℂ))))
    have hUg := (measurable_KscaleIntegrand (σ := σ) hgm).comp
      (hUf.prodMk (measurable_fst.comp measurable_snd))
    have hVj := (measurable_KscaleIntegrand (σ := τ) hjm).comp
      (hVf.prodMk (measurable_snd.comp measurable_snd))
    exact ((hUe.mul hVe).mul ((Complex.continuous_conj.measurable.comp hUg).mul hVj))
      |>.aestronglyMeasurable
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ).prod volume)).ae hpos] with p hp
    rcases hp with ⟨hpU, hpV⟩
    simp only [norm_mul, Complex.norm_conj]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpU, Complex.norm_cpow_eq_rpow_re_of_pos hpV]
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num [Complex.div_re]
    rw [hre]
    calc
      _ ≤ (U p.1 ^ (-(1 / 2 : ℝ)) * V p.1 ^ (-(1 / 2 : ℝ))) *
          ((U p.1 ^ (-σ) * ‖g p.2.1‖) * (V p.1 ^ (-τ) * ‖j p.2.2‖)) := by
        gcongr
        · exact norm_KscaleIntegrand_le hσ hpU p.2.1
        · exact norm_KscaleIntegrand_le hτ hpV p.2.2
      _ = _ := by
        simp only [sub_eq_add_neg]
        rw [Real.rpow_add hpU, Real.rpow_add hpV]
        ring

private noncomputable def EulerScaleKernel (s z : ℂ) (x y : ℝ) : ℂ :=
  (x : ℂ) ^ (-(1 / 2) - s) * (y : ℂ) ^ (-(1 / 2) - z)

private noncomputable def KscalePairIntegrand (K : ℂ → ℂ → ℂ) (σ τ : ℝ)
    (g j : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  K (onLine σ p.1) (starRingEnd ℂ (onLine τ p.2)) * starRingEnd ℂ (g p.1) * j p.2 /
    ((1 + onLine σ p.1) * (1 + starRingEnd ℂ (onLine τ p.2)))

private theorem KscaleIntegrand_conj {σ x : ℝ} {g : ℝ → ℂ} (hx : 0 < x) (t : ℝ) :
    starRingEnd ℂ (KscaleIntegrand σ g x t) =
      (x : ℂ) ^ (-onLine σ t) * starRingEnd ℂ (g t) / (1 + onLine σ t) := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  have hc := Complex.conj_cpow (x : ℂ) (-onLine σ t) harg
  simp only [map_neg] at hc
  simp only [KscaleIntegrand, map_div₀, map_mul, map_add, map_one, Complex.conj_conj]
  rw [← hc, Complex.conj_ofReal]

private theorem EulerScaleKernel_pair_eq {σ τ x y : ℝ} {g j : ℝ → ℂ}
    (hx : 0 < x) (hy : 0 < y) (t u : ℝ) :
    (((x : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-(1 / 2 : ℂ))) *
      (starRingEnd ℂ (KscaleIntegrand σ g x t) * KscaleIntegrand τ j y u)) =
      KscalePairIntegrand (fun s z => EulerScaleKernel s z x y) σ τ g j (t, u) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [KscaleIntegrand_conj hx]
  unfold KscaleIntegrand KscalePairIntegrand EulerScaleKernel
  simp only
  rw [sub_eq_add_neg, sub_eq_add_neg, Complex.cpow_add _ _ hxC, Complex.cpow_add _ _ hyC]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def scaleLineProduct (X Y : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-(1 / 2 : ℂ))) *
    (starRingEnd ℂ (X x) * Y y)

private theorem EulerScaleKernel_pair_integral {μ : Measure ℝ} [SFinite μ]
    {U V : ℝ → ℝ} {σ τ : ℝ} {g j : ℝ → ℂ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hU : Measurable U) (hV : Measurable V)
    (hgm : Measurable g) (hjm : Measurable j) (hg : Integrable g) (hj : Integrable j)
    (hpos : ∀ᵐ a ∂μ, 0 < U a ∧ 0 < V a)
    (hpow : Integrable (fun a => U a ^ (-(1 / 2 : ℝ) - σ) *
      V a ^ (-(1 / 2 : ℝ) - τ)) μ) :
    let K : ℂ → ℂ → ℂ := fun s z => ∫ a, EulerScaleKernel s z (U a) (V a) ∂μ
    Integrable (KscalePairIntegrand K σ τ g j) ((volume : Measure ℝ).prod volume) ∧
    Integrable (fun a => scaleLineProduct (KscaleLine σ g) (KscaleLine τ j) (U a) (V a)) μ ∧
      (∫ p : ℝ × ℝ, KscalePairIntegrand K σ τ g j p ∂(volume.prod volume)) =
        ∫ a, scaleLineProduct (KscaleLine σ g) (KscaleLine τ j) (U a) (V a) ∂μ := by
  let K : ℂ → ℂ → ℂ := fun s z => ∫ a, EulerScaleKernel s z (U a) (V a) ∂μ
  let F : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    ((U p.1 : ℂ) ^ (-(1 / 2 : ℂ)) * (V p.1 : ℂ) ^ (-(1 / 2 : ℂ))) *
      (starRingEnd ℂ (KscaleIntegrand σ g (U p.1) p.2.1) * KscaleIntegrand τ j (V p.1) p.2.2)
  have hint : Integrable F (μ.prod ((volume : Measure ℝ).prod volume)) :=
    integrable_Euler_line_pair hσ hτ hU hV hgm hjm hg hj hpos hpow
  have heq (p : ℝ × ℝ) : (∫ a, F (a, p) ∂μ) = KscalePairIntegrand K σ τ g j p := calc
    _ = ∫ a, KscalePairIntegrand (fun s z => EulerScaleKernel s z (U a) (V a)) σ τ g j p ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpos] with a ha
      exact EulerScaleKernel_pair_eq ha.1 ha.2 p.1 p.2
    _ = _ := by
      unfold KscalePairIntegrand K
      rw [integral_div, integral_mul_const, integral_mul_const]
  have hfactor (a : ℝ) : (∫ p : ℝ × ℝ, F (a, p) ∂(volume.prod volume)) =
      scaleLineProduct (KscaleLine σ g) (KscaleLine τ j) (U a) (V a) := by
    simp only [F, integral_const_mul]
    rw [integral_prod_mul (fun t => starRingEnd ℂ (KscaleIntegrand σ g (U a) t))
      (fun u => KscaleIntegrand τ j (V a) u), integral_conj]
    rfl
  refine ⟨hint.integral_prod_right.congr (Filter.Eventually.of_forall heq),
    hint.integral_prod_left.congr (Filter.Eventually.of_forall hfactor), ?_⟩
  change (∫ p : ℝ × ℝ, KscalePairIntegrand K σ τ g j p ∂(volume.prod volume)) = _
  calc
    _ = ∫ p : ℝ × ℝ, ∫ a, F (a, p) ∂μ ∂(volume.prod volume) := by simp_rw [heq]
    _ = ∫ a, ∫ p : ℝ × ℝ, F (a, p) ∂(volume.prod volume) ∂μ := (integral_integral_swap hint).symm
    _ = _ := by simp_rw [hfactor]

private theorem EulerScaleKernel_integrable_norm {μ : Measure ℝ} {σ τ : ℝ} {U V : ℝ → ℝ}
    (hpos : ∀ᵐ a ∂μ, 0 < U a ∧ 0 < V a)
    (h : Integrable (fun a => EulerScaleKernel (σ : ℂ) (τ : ℂ) (U a) (V a)) μ) :
    Integrable (fun a => U a ^ (-(1 / 2 : ℝ) - σ) * V a ^ (-(1 / 2 : ℝ) - τ)) μ := by
  refine h.norm.congr ?_
  filter_upwards [hpos] with a ha
  unfold EulerScaleKernel
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha.1, Complex.norm_cpow_eq_rpow_re_of_pos ha.2]
  norm_num [Complex.sub_re, Complex.div_re]

private theorem single_scale_pair_integrable {A σ τ : ℝ} {g j : ℝ → ℂ}
    (hA : 0 < A) (hσ : 0 < σ) (hτ : 0 < τ) (hσ₁ : σ < 1 / 2) (hτ₁ : τ < 1 / 2)
    (hgm : Measurable g) (hjm : Measurable j) (hg : Integrable g) (hj : Integrable j) :
    let K : ℂ → ℂ → ℂ := fun s z => (A : ℂ) ^ (-(s + z)) * Kminus s z
    let X : ℝ → ℂ := KscaleLine σ g
    let Y : ℝ → ℂ := KscaleLine τ j
    Integrable (KscalePairIntegrand K σ τ g j) ((volume : Measure ℝ).prod volume) ∧
    IntegrableOn (fun x => scaleLineProduct X Y x (x + A)) (Set.Ioi 0) ∧
    IntegrableOn (fun x => scaleLineProduct X Y (x + A) x) (Set.Ioi 0) ∧
    IntegrableOn (fun x => scaleLineProduct X Y x (A - x)) (Set.Ioo 0 A) ∧
    (∫ p : ℝ × ℝ, KscalePairIntegrand K σ τ g j p ∂(volume.prod volume)) =
      (∫ x in Set.Ioi (0 : ℝ), scaleLineProduct X Y x (x + A)) +
      (∫ x in Set.Ioi (0 : ℝ), scaleLineProduct X Y (x + A) x) -
      (∫ x in Set.Ioo (0 : ℝ) A, scaleLineProduct X Y x (A - x)) := by
  let K₁ (s z : ℂ) := ∫ x in Set.Ioi (0 : ℝ), EulerScaleKernel s z x (x + A)
  let K₂ (s z : ℂ) := ∫ x in Set.Ioi (0 : ℝ), EulerScaleKernel s z (x + A) x
  let K₃ (s z : ℂ) := ∫ x in Set.Ioo (0 : ℝ) A, EulerScaleKernel s z x (A - x)
  have hsum (s z : ℂ) : (A : ℂ) ^ (-(s + z)) * Kminus s z = K₁ s z + K₂ s z - K₃ s z := by
    simpa [K₁, K₂, K₃, EulerScaleKernel, mul_comm, Complex.ofReal_sub] using
      (Kminus_scale_eq_euler_integrals (s := s) (z := z) hA)
  have hpos₁ : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < x ∧ 0 < x + A :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => ⟨hx, add_pos hx hA⟩
  have hpos₂ : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < x + A ∧ 0 < x :=
    hpos₁.mono fun _ hx => hx.symm
  have hpos₃ : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) A), 0 < x ∧ 0 < A - x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => ⟨hx.1, sub_pos.mpr hx.2⟩
  have hSumRe : 0 < ((σ : ℂ) + (τ : ℂ)).re := by simpa using add_pos hσ hτ
  have hσ' : (σ : ℂ).re < 1 / 2 := by simpa using hσ₁
  have hτ' : (τ : ℂ).re < 1 / 2 := by simpa using hτ₁
  have h1 := EulerScaleKernel_pair_integral (U := id) (V := fun x => x + A) hσ.le hτ.le measurable_id
    (measurable_id.add measurable_const) hgm hjm hg hj hpos₁
    (EulerScaleKernel_integrable_norm (σ := σ) (τ := τ) hpos₁ (integrableOn_Kminus_first hA hσ' hSumRe))
  have h2 := EulerScaleKernel_pair_integral (U := fun x => x + A) (V := id) hσ.le hτ.le (measurable_id.add measurable_const)
    measurable_id hgm hjm hg hj hpos₂ (EulerScaleKernel_integrable_norm (σ := σ) (τ := τ) hpos₂ (by
      simpa only [IntegrableOn, EulerScaleKernel, id_eq, mul_comm] using integrableOn_Kminus_second hA hτ' hSumRe))
  have h3 := EulerScaleKernel_pair_integral (U := id) (V := fun x => A - x) hσ.le hτ.le measurable_id
    (measurable_const.sub measurable_id) hgm hjm hg hj hpos₃
    (EulerScaleKernel_integrable_norm (σ := σ) (τ := τ) hpos₃ (by
      simpa only [IntegrableOn, EulerScaleKernel, id_eq, Complex.ofReal_sub] using integrableOn_Kminus_third hA hσ' hτ'))
  have hp : KscalePairIntegrand (fun s z => (A : ℂ) ^ (-(s + z)) * Kminus s z) σ τ g j =
      KscalePairIntegrand K₁ σ τ g j + KscalePairIntegrand K₂ σ τ g j -
        KscalePairIntegrand K₃ σ τ g j := by
    funext p
    simp only [KscalePairIntegrand, Pi.sub_apply, Pi.add_apply]
    rw [hsum]
    ring
  dsimp only
  rw [hp]
  have hlin := integral_sub (h1.1.add h2.1) h3.1
  refine ⟨(h1.1.add h2.1).sub h3.1, h1.2.1, h2.2.1, h3.2.1, ?_⟩
  refine hlin.trans ?_
  exact congrArg₂ (· - ·) ((integral_add h1.1 h2.1).trans (congrArg₂ (· + ·) h1.2.2 h2.2.2)) h3.2.2

private theorem conj_TquadFormKernel_eq_pairs (K : ℂ → ℂ → ℂ) (α β : ℝ) (h : ContourFun)
    (hαα : Integrable (KscalePairIntegrand K α α h.1 h.1) (volume.prod volume))
    (hαβ : Integrable (KscalePairIntegrand K α β h.1 h.2) (volume.prod volume))
    (hβα : Integrable (KscalePairIntegrand K β α h.2 h.1) (volume.prod volume))
    (hββ : Integrable (KscalePairIntegrand K β β h.2 h.2) (volume.prod volume)) :
    starRingEnd ℂ (TquadFormKernel (fun s z => K s (starRingEnd ℂ z) /
      ((1 + s) * (1 + starRingEnd ℂ z))) α β h) =
      ((∫ p : ℝ × ℝ, KscalePairIntegrand K α α h.1 h.1 p ∂(volume.prod volume)) +
        (∫ p : ℝ × ℝ, KscalePairIntegrand K α β h.1 h.2 p ∂(volume.prod volume))) +
      ((∫ p : ℝ × ℝ, KscalePairIntegrand K β α h.2 h.1 p ∂(volume.prod volume)) +
        (∫ p : ℝ × ℝ, KscalePairIntegrand K β β h.2 h.2 p ∂(volume.prod volume))) := by
  let K' (s z : ℂ) := K s (starRingEnd ℂ z) / ((1 + s) * (1 + starRingEnd ℂ z))
  have hinner (σ τ : ℝ) (g j : ℝ → ℂ) (t : ℝ) :
      (∫ u : ℝ, K' (onLine σ t) (onLine τ u) * j u) * starRingEnd ℂ (g t) =
        ∫ u : ℝ, KscalePairIntegrand K σ τ g j (t, u) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    simp only [K', KscalePairIntegrand, div_eq_mul_inv]
    ring
  have hrow (σ : ℝ) (g : ℝ → ℂ)
      (ha : Integrable (KscalePairIntegrand K σ α g h.1) (volume.prod volume))
      (hb : Integrable (KscalePairIntegrand K σ β g h.2) (volume.prod volume)) :
      starRingEnd ℂ (∫ t : ℝ, starRingEnd ℂ (TapplyKernel K' α β (onLine σ t) h) * g t) =
        (∫ p : ℝ × ℝ, KscalePairIntegrand K σ α g h.1 p ∂(volume.prod volume)) +
        (∫ p : ℝ × ℝ, KscalePairIntegrand K σ β g h.2 p ∂(volume.prod volume)) := by
    rw [← integral_conj]
    simp only [map_mul, Complex.conj_conj, TapplyKernel, add_mul, hinner]
    rw [integral_add ha.integral_prod_left hb.integral_prod_left,
      ← integral_prod _ ha, ← integral_prod _ hb]
  unfold TquadFormKernel
  rw [map_add, hrow α h.1 hαα hαβ, hrow β h.2 hβα hββ]

private theorem integral_scaleLineProduct_add {μ : Measure ℝ} {U V : ℝ → ℝ} {X Y : ℝ → ℂ}
    (hXX : Integrable (fun x => scaleLineProduct X X (U x) (V x)) μ)
    (hXY : Integrable (fun x => scaleLineProduct X Y (U x) (V x)) μ)
    (hYX : Integrable (fun x => scaleLineProduct Y X (U x) (V x)) μ)
    (hYY : Integrable (fun x => scaleLineProduct Y Y (U x) (V x)) μ) :
    (∫ x, scaleLineProduct (X + Y) (X + Y) (U x) (V x) ∂μ) =
      ((∫ x, scaleLineProduct X X (U x) (V x) ∂μ) +
        (∫ x, scaleLineProduct X Y (U x) (V x) ∂μ)) +
      ((∫ x, scaleLineProduct Y X (U x) (V x) ∂μ) +
        (∫ x, scaleLineProduct Y Y (U x) (V x) ∂μ)) := by
  have heq (a b : ℝ) : scaleLineProduct (X + Y) (X + Y) a b =
      (scaleLineProduct X X a b + scaleLineProduct X Y a b) +
        (scaleLineProduct Y X a b + scaleLineProduct Y Y a b) := by
    simp only [scaleLineProduct, Pi.add_apply, map_add]
    ring
  simp_rw [heq]
  exact (integral_add (hXX.add hXY) (hYX.add hYY)).trans
    (congrArg₂ (· + ·) (integral_add hXX hXY) (integral_add hYX hYY))

private theorem scaleLineProduct_reflect {X : ℝ → ℂ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    scaleLineProduct X X y x = starRingEnd ℂ (scaleLineProduct X X x y) := by
  simp only [scaleLineProduct, map_mul, star_cpow_neg_half hx, star_cpow_neg_half hy,
    Complex.conj_conj]
  ring

/-- A scale quadratic form depends only on the sum of its two arithmetic line functionals. -/
theorem Kscale_quadForm_eq_Fh_of_line_sum {α β Ξ A : ℝ}
    {p : ℝ → ℂ} {h : ContourFun}
    (hα : 0 < α) (hβ : 0 < β) (hα₁ : α < 1 / 2) (hβ₁ : β < 1 / 2)
    (hca : Measurable h.1) (hcb : Measurable h.2) (hia : Integrable h.1) (hib : Integrable h.2)
    (hsum : ∀ x : ℝ, 0 < x → KscaleLine α h.1 x + KscaleLine β h.2 x = Lplus Ξ α β p x) (hA : 0 < A) :
    TquadFormKernel (fun s z =>
      (A : ℂ) ^ (-(s + starRingEnd ℂ z)) * Kminus s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h =
      (Fh Ξ α β p A : ℂ) := by
  let X := KscaleLine α h.1
  let Y := KscaleLine β h.2
  obtain ⟨haa, haa₁, haa₂, haa₃, haaEq⟩ :=
    single_scale_pair_integrable hA hα hα hα₁ hα₁ hca hca hia hia
  obtain ⟨hab, hab₁, hab₂, hab₃, habEq⟩ :=
    single_scale_pair_integrable hA hα hβ hα₁ hβ₁ hca hcb hia hib
  obtain ⟨hba, hba₁, hba₂, hba₃, hbaEq⟩ :=
    single_scale_pair_integrable hA hβ hα hβ₁ hα₁ hcb hca hib hia
  obtain ⟨hbb, hbb₁, hbb₂, hbb₃, hbbEq⟩ :=
    single_scale_pair_integrable hA hβ hβ hβ₁ hβ₁ hcb hcb hib hib
  have hsum' (x : ℝ) (hx : 0 < x) : (X+Y) x = Lplus Ξ α β p x := hsum x hx
  have hpoint {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      scaleLineProduct (X + Y) (X + Y) x y =
        ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-(1 / 2 : ℂ))) *
          Lminus Ξ α β p x * Lplus Ξ α β p y := by
    rw [scaleLineProduct, hsum' x hx, hsum' y hy, ← Lminus_eq_conj_Lplus]
    ring
  have hI₁ : (∫ x in Set.Ioi (0 : ℝ), scaleLineProduct (X + Y) (X + Y) x (x + A)) =
      I1 Ξ α β p A :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => hpoint hx (add_pos hx hA))
  have hI₂ : (∫ x in Set.Ioi (0 : ℝ), scaleLineProduct (X + Y) (X + Y) (x + A) x) =
      starRingEnd ℂ (I1 Ξ α β p A) := by
    rw [← hI₁, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => scaleLineProduct_reflect hx (add_pos hx hA))
  have hI₃ : (∫ x in Set.Ioo (0 : ℝ) A, scaleLineProduct (X + Y) (X + Y) x (A - x)) =
      I3 Ξ α β p A :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => hpoint hx.1 (sub_pos.mpr hx.2))
  have hgroup₁ := (integral_scaleLineProduct_add haa₁ hab₁ hba₁ hbb₁).symm.trans hI₁
  have hgroup₂ := (integral_scaleLineProduct_add haa₂ hab₂ hba₂ hbb₂).symm.trans hI₂
  have hgroup₃ := (integral_scaleLineProduct_add haa₃ hab₃ hba₃ hbb₃).symm.trans hI₃
  have hfinal := conj_TquadFormKernel_eq_pairs
    (fun s z => (A : ℂ) ^ (-(s + z)) * Kminus s z) α β h haa hab hba hbb
  rw [haaEq, habEq, hbaEq, hbbEq] at hfinal
  have hIm : (I3 Ξ α β p A).im = 0 := by
    have hconj := congrArg Complex.im (I3_eq_conj (Ξ := Ξ) (α := α) (β := β) p hA)
    simp only [Complex.conj_im] at hconj
    linarith
  have hre : I1 Ξ α β p A + starRingEnd ℂ (I1 Ξ α β p A) - I3 Ξ α β p A =
      (Fh Ξ α β p A : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.sub_re, Complex.ofReal_re, Fh]
      ring
    · simp [hIm]
  have hresult : starRingEnd ℂ
      (TquadFormKernel (fun s z =>
        (A : ℂ) ^ (-(s + starRingEnd ℂ z)) * Kminus s (starRingEnd ℂ z) /
          ((1 + s) * (1 + starRingEnd ℂ z))) α β h) = (Fh Ξ α β p A : ℂ) := by
    rw [hfinal, ← hre]
    linear_combination hgroup₁ + hgroup₂ - hgroup₃
  simpa only [Complex.conj_conj, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hresult

private noncomputable def etaScaleKernelFactor (N : ℕ) (ε ρ : ℝ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * etaScaleDensityFactor N ε ρ (s + z) * Kminus s z

private noncomputable def scaleKernel (A : ℝ) (s z : ℂ) : ℂ :=
  (A : ℂ) ^ (-(s + z)) * Kminus s z

private noncomputable def etaScaleCoeff (N : ℕ) (ε ρ : ℝ) (p : ℕ × ℕ) : ℂ :=
  (etaScaleWeight ρ p.1 : ℂ) * cCoeffAbel ε N (p.2 + 1)

/-- The single-scale Appendix K model is the quadratic form of the scaled Beta
kernel on a smooth band-limited contour element. -/
theorem Kscale_quadForm_eq_Fh {α β Ξ A : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα₁ : α < 1 / 2) (hβ₁ : β < 1 / 2)
    (hαβ : α ≠ β) (hA : 0 < A) :
    TquadFormKernel (fun s z =>
      (A : ℂ) ^ (-(s + starRingEnd ℂ z)) * Kminus s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h =
      (Fh Ξ α β (appendixProfileOfDensity Ψ) A : ℂ) := by
  apply Kscale_quadForm_eq_Fh_of_line_sum hα hβ hα₁ hβ₁
    (appendixBand_continuous_line1 B).measurable (appendixBand_continuous_line2 B).measurable
  · rw [B.lineα]; exact holBand_integrable_line B.compact B.smooth α
  · rw [B.lineβ]; exact holBand_integrable_line B.compact B.smooth β
  · exact fun x hx => KscaleLine_sum_eq_Lplus B (by linarith) (by linarith) hαβ hx
  · exact hA

private theorem etaScalePair_hasSum {N : ℕ} {ε ρ σ τ : ℝ} {g j : ℝ → ℂ}
    (hN : 0 < N) (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hσ : 0 < σ) (hτ : 0 < τ) (hσ₁ : σ < 1 / 2) (hτ₁ : τ < 1 / 2)
    (hgm : Measurable g) (hjm : Measurable j) (hg : Integrable g) (hj : Integrable j) :
    let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let Q := KscalePairIntegrand (etaScaleKernelFactor N ε ρ) σ τ g j
    let terms := fun i : ℕ × ℕ => etaScaleCoeff N ε ρ i *
      ∫ p, KscalePairIntegrand (scaleKernel (etaScale N i.1 i.2)) σ τ g j p ∂μ
    Integrable Q μ ∧ Summable (fun i => ‖terms i‖) ∧ HasSum terms (∫ p, Q p ∂μ) := by
  dsimp only
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let J := KscalePairIntegrand Kminus σ τ g j
  let W := fun p : ℝ × ℝ => onLine σ p.1 + starRingEnd ℂ (onLine τ p.2)
  let Q := KscalePairIntegrand (etaScaleKernelFactor N ε ρ) σ τ g j
  let F := fun i : ℕ × ℕ => fun p : ℝ × ℝ => etaScaleCoeff N ε ρ i *
    KscalePairIntegrand (scaleKernel (etaScale N i.1 i.2)) σ τ g j p
  have hJ : Integrable J μ := by
    simpa only [J, KscalePairIntegrand, Complex.ofReal_one, Complex.one_cpow, one_mul] using
      (single_scale_pair_integrable (by norm_num : 0 < (1 : ℝ)) hσ hτ hσ₁ hτ₁ hgm hjm hg hj).1
  have hF (i : ℕ × ℕ) : Integrable (F i) μ :=
    ((single_scale_pair_integrable (etaScale_pos hN i.1 i.2) hσ hτ hσ₁ hτ₁ hgm hjm hg hj).1).const_mul _
  have hW (p : ℝ × ℝ) : (W p).re = σ + τ := by simp [W, onLine]
  have hw₀ : 0 < σ + τ := by linarith
  have hw₁ : σ + τ < 1 := by linarith
  have hfactor (i : ℕ × ℕ) (p : ℝ × ℝ) : F i p =
      etaScaleDensityTerm N ε ρ (W p) i * J p := by
    unfold F etaScaleDensityTerm etaScaleCoeff J KscalePairIntegrand scaleKernel W
    ring
  let A := fun i : ℕ × ℕ => ‖etaScaleDensityTerm N ε ρ ((σ + τ : ℝ) : ℂ) i‖
  have hA : Summable A :=
    summable_norm_etaScaleDensityTerm N hε hρ₀ hρ₁ (by simpa using hw₀) (by simpa using hw₁)
  have hn (i : ℕ × ℕ) (p : ℝ × ℝ) : ‖F i p‖ = A i * ‖J p‖ := by
    rw [hfactor, norm_mul]
    congr 1
    unfold A etaScaleDensityTerm
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (etaScale_pos hN _ _),
      Complex.neg_re, Complex.ofReal_re, hW]
  have hsum : Summable (fun i => ∫ p, ‖F i p‖ ∂μ) := by
    refine (hA.mul_right (∫ p, ‖J p‖ ∂μ)).congr fun i => ?_
    simp_rw [hn]
    exact (integral_const_mul (A i) (fun p => ‖J p‖)).symm
  have hQeq (p : ℝ × ℝ) : Q p = ∑' i, F i p := by
    have hD := etaScaleDensityFactor_eq_tsum N hε hρ₀ hρ₁
      (show 0 < (W p).re by rwa [hW]) (show (W p).re < 1 by rwa [hW])
    have hq : Q p =
        ((N : ℂ) ^ (-W p) * etaScaleDensityFactor N ε ρ (W p)) * J p := by
      unfold Q etaScaleKernelFactor J KscalePairIntegrand W
      ring
    rw [hq, hD, ← tsum_mul_right]
    exact tsum_congr fun i => (hfactor i p).symm
  have hQint : Integrable Q μ := by
    have hQmeas : AEStronglyMeasurable Q μ := by
      rw [funext hQeq]
      exact (AEMeasurable.tsum fun i => (hF i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine (hJ.norm.const_mul (∑' i, A i)).mono' hQmeas ?_
    filter_upwards with p
    rw [hQeq]
    have ht : Summable (fun i => ‖F i p‖) := by simpa only [hn] using hA.mul_right ‖J p‖
    calc
      _ ≤ ∑' i, ‖F i p‖ := norm_tsum_le_tsum_norm ht
      _ = _ := by simp only [hn, tsum_mul_right]
  have ht := hasSum_integral_of_summable_integral_norm hF hsum
  let T := fun i : ℕ × ℕ => etaScaleCoeff N ε ρ i *
    ∫ p, KscalePairIntegrand (scaleKernel (etaScale N i.1 i.2)) σ τ g j p ∂μ
  have heq : (fun i => ∫ p, F i p ∂μ) = T := funext fun _ => integral_const_mul _ _
  change Integrable Q μ ∧ Summable (fun i => ‖T i‖) ∧ HasSum T (∫ p, Q p ∂μ)
  rw [← heq]
  refine ⟨hQint, ?_, ?_⟩
  · exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
  · rw [funext hQeq]
    exact ht

/-- The Gamma-continued model kernel with damped eta and dyadic factors. -/
noncomputable def etaScaleKernel (N : ℕ) (ε ρ : ℝ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * etaScaleDensity N ε ρ (s + z) * KminusG s z

private theorem etaScaleKernel_pair_eq {N : ℕ} {ε ρ σ τ : ℝ}
    {g j : ℝ → ℂ} (hσ : 0 < σ) (hτ : 0 < τ) (hσ₁ : σ < 1 / 2) (hτ₁ : τ < 1 / 2) :
    KscalePairIntegrand (etaScaleKernel N ε ρ) σ τ g j =
      fun p => -(singularSeries N : ℂ) * KscalePairIntegrand (etaScaleKernelFactor N ε ρ) σ τ g j p := by
  funext p
  unfold KscalePairIntegrand etaScaleKernel etaScaleKernelFactor etaScaleDensity
  rw [KminusG_eq_Kminus
    (by simpa [onLine] using hσ) (by simpa [onLine] using hτ)
    (by simpa [onLine] using hσ₁) (by simpa [onLine] using hτ₁)]
  ring

/-- The regularised contour expansion for any line data yielding this profile functional. -/
theorem etaScaleKernel_quadForm_eq_of_line_sum {N : ℕ} {α β Ξ ε ρ : ℝ}
    {f : ℝ → ℂ} {h : ContourFun}
    (hα : 0 < α) (hβ : 0 < β) (hα₁ : α < 1 / 2) (hβ₁ : β < 1 / 2)
    (hma : Measurable h.1) (hmb : Measurable h.2) (hia : Integrable h.1) (hib : Integrable h.2)
    (hsum : ∀ x : ℝ, 0 < x → KscaleLine α h.1 x + KscaleLine β h.2 x = Lplus Ξ α β f x) (hN : 0 < N) (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let terms := fun p : ℕ × ℕ => (etaScaleWeight ρ p.1 : ℂ) * cCoeffAbel ε N (p.2 + 1) *
      (Fh Ξ α β f (etaScale N p.1 p.2) : ℂ)
    Summable (fun p => ‖terms p‖) ∧
      TquadFormKernel (fun s z => etaScaleKernel N ε ρ s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h =
      -(singularSeries N : ℂ) * ∑' p : ℕ × ℕ, terms p := by
  dsimp only
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let terms := fun p : ℕ × ℕ => etaScaleCoeff N ε ρ p *
    (Fh Ξ α β f (etaScale N p.1 p.2) : ℂ)
  let Q := TquadFormKernel (fun s z => etaScaleKernel N ε ρ s (starRingEnd ℂ z) /
    ((1 + s) * (1 + starRingEnd ℂ z))) α β h
  let S := -(singularSeries N : ℂ)
  have ha := etaScalePair_hasSum hN hε hρ₀ hρ₁ hα hα hα₁ hα₁ hma hma hia hia
  have hb := etaScalePair_hasSum hN hε hρ₀ hρ₁ hα hβ hα₁ hβ₁ hma hmb hia hib
  have hc := etaScalePair_hasSum hN hε hρ₀ hρ₁ hβ hα hβ₁ hα₁ hmb hma hib hia
  have hd := etaScalePair_hasSum hN hε hρ₀ hρ₁ hβ hβ hβ₁ hβ₁ hmb hmb hib hib
  let Ia := fun p : ℕ × ℕ => ∫ t,
    KscalePairIntegrand (scaleKernel (etaScale N p.1 p.2)) α α h.1 h.1 t ∂μ
  let Ib := fun p : ℕ × ℕ => ∫ t,
    KscalePairIntegrand (scaleKernel (etaScale N p.1 p.2)) α β h.1 h.2 t ∂μ
  let Ic := fun p : ℕ × ℕ => ∫ t,
    KscalePairIntegrand (scaleKernel (etaScale N p.1 p.2)) β α h.2 h.1 t ∂μ
  let Id := fun p : ℕ × ℕ => ∫ t,
    KscalePairIntegrand (scaleKernel (etaScale N p.1 p.2)) β β h.2 h.2 t ∂μ
  have hi (p : ℕ × ℕ) : (Ia p + Ib p) + (Ic p + Id p) =
      (Fh Ξ α β f (etaScale N p.1 p.2) : ℂ) := by
    have hA := etaScale_pos hN p.1 p.2
    have hp := conj_TquadFormKernel_eq_pairs (scaleKernel (etaScale N p.1 p.2)) α β h
      (single_scale_pair_integrable hA hα hα hα₁ hα₁ hma hma hia hia).1
      (single_scale_pair_integrable hA hα hβ hα₁ hβ₁ hma hmb hia hib).1
      (single_scale_pair_integrable hA hβ hα hβ₁ hα₁ hmb hma hib hia).1
      (single_scale_pair_integrable hA hβ hβ hβ₁ hβ₁ hmb hmb hib hib).1
    dsimp only [scaleKernel] at hp
    rw [Kscale_quadForm_eq_Fh_of_line_sum hα hβ hα₁ hβ₁ hma hmb hia hib hsum hA, Complex.conj_ofReal] at hp
    exact hp.symm
  have hnorm : Summable (fun p => ‖terms p‖) := by
    refine ((ha.2.1.add hb.2.1).add (hc.2.1.add hd.2.1)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    change ‖terms p‖ ≤ (‖etaScaleCoeff N ε ρ p * Ia p‖ + ‖etaScaleCoeff N ε ρ p * Ib p‖) +
      (‖etaScaleCoeff N ε ρ p * Ic p‖ + ‖etaScaleCoeff N ε ρ p * Id p‖)
    rw [show terms p = _ from congrArg (etaScaleCoeff N ε ρ p * ·) (hi p).symm]
    simp only [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  refine ⟨hnorm, ?_⟩
  have hqa := etaScaleKernel_pair_eq (N := N) (ε := ε) (ρ := ρ)
    (g := h.1) (j := h.1) hα hα hα₁ hα₁
  have hqb := etaScaleKernel_pair_eq (N := N) (ε := ε) (ρ := ρ)
    (g := h.1) (j := h.2) hα hβ hα₁ hβ₁
  have hqc := etaScaleKernel_pair_eq (N := N) (ε := ε) (ρ := ρ)
    (g := h.2) (j := h.1) hβ hα hβ₁ hα₁
  have hqd := etaScaleKernel_pair_eq (N := N) (ε := ε) (ρ := ρ)
    (g := h.2) (j := h.2) hβ hβ hβ₁ hβ₁
  have hquad := conj_TquadFormKernel_eq_pairs (etaScaleKernel N ε ρ) α β h
    (hqa ▸ ha.1.const_mul S) (hqb ▸ hb.1.const_mul S)
    (hqc ▸ hc.1.const_mul S) (hqd ▸ hd.1.const_mul S)
  rw [hqa, hqb, hqc, hqd] at hquad
  simp only [integral_const_mul, ← mul_add] at hquad
  have hs := ((ha.2.2.add hb.2.2).add (hc.2.2.add hd.2.2)).mul_left S
  have hrewrite (p : ℕ × ℕ) :
      S * ((etaScaleCoeff N ε ρ p * Ia p + etaScaleCoeff N ε ρ p * Ib p) +
        (etaScaleCoeff N ε ρ p * Ic p + etaScaleCoeff N ε ρ p * Id p)) =
        S * terms p := by
    simp only [← mul_add, hi, terms]
  have hs' : HasSum (fun p => S * terms p) (starRingEnd ℂ Q) := by
    rw [← funext hrewrite, hquad]
    exact hs
  have hconj (p : ℕ × ℕ) : starRingEnd ℂ (S * terms p) = S * terms p := by
    simp only [S, terms, etaScaleCoeff, map_mul, map_neg, Complex.conj_ofReal, conj_cCoeffAbel]
  have hQ := Complex.hasSum_conj'.mpr hs'
  have ht : HasSum (fun p => S * terms p) Q := by
    simpa only [hconj, Complex.conj_conj] using hQ
  change Q = S * ∑' p : ℕ × ℕ, terms p
  rw [← tsum_mul_left, ht.tsum_eq]

/-- At positive Abel damping the continued kernel has an absolutely convergent
scale expansion after integration against a band-limited contour element. -/
theorem etaScaleKernel_quadForm_eq {N : ℕ} {α β Ξ ε ρ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα₁ : α < 1 / 2) (hβ₁ : β < 1 / 2)
    (hαβ : α ≠ β) (hN : 0 < N) (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let terms := fun p : ℕ × ℕ => (etaScaleWeight ρ p.1 : ℂ) * cCoeffAbel ε N (p.2 + 1) *
      (Fh Ξ α β (appendixProfileOfDensity Ψ) (etaScale N p.1 p.2) : ℂ)
    Summable (fun p => ‖terms p‖) ∧
      TquadFormKernel (fun s z => etaScaleKernel N ε ρ s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h =
      -(singularSeries N : ℂ) * ∑' p : ℕ × ℕ, terms p := by
  apply etaScaleKernel_quadForm_eq_of_line_sum hα hβ hα₁ hβ₁
    (appendixBand_continuous_line1 B).measurable (appendixBand_continuous_line2 B).measurable
    _ _ (fun x hx => KscaleLine_sum_eq_Lplus B (by linarith) (by linarith) hαβ hx) hN hε hρ₀ hρ₁
  · rw [B.lineα]; exact holBand_integrable_line B.compact B.smooth α
  · rw [B.lineβ]; exact holBand_integrable_line B.compact B.smooth β

/-- The damped quadratic form as a dyadic sum of inner Dirichlet scale sums. -/
theorem etaScaleKernel_quadForm_eq_iterated {N : ℕ} {α β Ξ ε ρ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα₁ : α < 1 / 2) (hβ₁ : β < 1 / 2)
    (hαβ : α ≠ β) (hN : 0 < N) (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    TquadFormKernel (fun s z => etaScaleKernel N ε ρ s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h =
      -(singularSeries N : ℂ) * ∑' j : ℕ, (etaScaleWeight ρ j : ℂ) *
        ∑' l : ℕ, cCoeffAbel ε N (l + 1) *
          (Fh Ξ α β (appendixProfileOfDensity Ψ) (etaScale N j l) : ℂ) := by
  obtain ⟨hs, heq⟩ := etaScaleKernel_quadForm_eq B hα hβ hα₁ hβ₁ hαβ hN hε hρ₀ hρ₁
  rw [heq, hs.of_norm.tsum_prod]
  simp only [mul_assoc, tsum_mul_left]

end BandCollapse
