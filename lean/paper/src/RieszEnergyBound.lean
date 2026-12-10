import RieszDirichletEnergy

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology
namespace BandCollapse

lemma rpow_weight_div_le_exp_two {N alpha beta u : ℝ}
    (hN : 0 < N) (halpha : 0 ≤ alpha)
    (halphaN : N ^ (2 * alpha) ≤ Real.exp 2)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    (N * u) ^ (2 * alpha) /
        (1 + (N * u) ^ (-2 * (beta - alpha))) ≤ Real.exp 2 := by
  have hNu : 0 < N * u := mul_pos hN hu
  have hbase : N * u ≤ N := by nlinarith
  have hpow : (N * u) ^ (2 * alpha) ≤ N ^ (2 * alpha) := by
    exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hden : 1 ≤ 1 + (N * u) ^ (-2 * (beta - alpha)) := by
    have hpos : 0 < (N * u) ^ (-2 * (beta - alpha)) :=
      Real.rpow_pos_of_pos hNu _
    linarith
  calc
    (N * u) ^ (2 * alpha) / (1 + (N * u) ^ (-2 * (beta - alpha)))
        ≤ (N * u) ^ (2 * alpha) / 1 := by
          gcongr
    _ = (N * u) ^ (2 * alpha) := div_one _
    _ ≤ N ^ (2 * alpha) := hpow
    _ ≤ Real.exp 2 := halphaN

/-- Pointwise comparison behind Proposition 7.4: on `0 < u <= 1` the exact
Dirichlet density is at most `e^2` times the unweighted density. -/
lemma riesz_energy_integrand_le_exp_two {N alpha beta u : ℝ}
    (hN : 0 < N) (halpha : 0 ≤ alpha)
    (halphaN : N ^ (2 * alpha) ≤ Real.exp 2)
    (hu : 0 < u) (hu1 : u ≤ 1) (d : ℝ) :
    (N * u) ^ (2 * alpha) * u ^ 3 /
        (1 + (N * u) ^ (-2 * (beta - alpha))) * d ^ 2
      ≤ Real.exp 2 * (u ^ 3 * d ^ 2) := by
  have hw := rpow_weight_div_le_exp_two (N := N) (alpha := alpha) (beta := beta)
    hN halpha halphaN hu hu1
  have hnonneg : 0 ≤ u ^ 3 * d ^ 2 := mul_nonneg (pow_nonneg hu.le 3) (sq_nonneg d)
  calc
    (N * u) ^ (2 * alpha) * u ^ 3 /
        (1 + (N * u) ^ (-2 * (beta - alpha))) * d ^ 2
        = ((N * u) ^ (2 * alpha) /
            (1 + (N * u) ^ (-2 * (beta - alpha)))) * (u ^ 3 * d ^ 2) := by ring
    _ ≤ Real.exp 2 * (u ^ 3 * d ^ 2) := by
          exact mul_le_mul_of_nonneg_right hw hnonneg


/-- Integrated form of the elementary comparison behind Proposition 7.4.
With `f` the Riesz angular profile, the sum of the two boundary norms is at
most `e^2/(2 pi)` times the unweighted Dirichlet integral, provided the two
relevant integrals are integrable. -/
theorem riesz_contour_norm_le_exp_two {N alpha beta a b : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (halpha : 0 < alpha)
    (halphaN : N ^ (2 * alpha) ≤ Real.exp 2)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0)
    (hIntE : Integrable (fun u : ℝ =>
      (N * u) ^ (2 * alpha) * u ^ 3 /
        (1 + (N * u) ^ (-2 * (beta - alpha))) *
        (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hIntF : Integrable (fun u : ℝ =>
      u ^ 3 * (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    let f := fun y : ℝ => (rieszAngularProfile N alpha beta φ y : ℂ)
    (∫ t : ℝ, ‖UH f (onLine alpha t)‖ ^ 2) +
      (∫ t : ℝ, ‖UH f (onLine beta t)‖ ^ 2)
      ≤ (Real.exp 2 / (2 * Real.pi)) *
          ∫ u in Set.Ioi (0 : ℝ),
            u ^ 3 * (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2 := by
  let ψ : ℝ → ℝ := fun x => φ x / Real.sqrt x
  let E : ℝ → ℝ := fun u =>
    (N * u) ^ (2 * alpha) * u ^ 3 /
      (1 + (N * u) ^ (-2 * (beta - alpha))) * (deriv ψ u) ^ 2
  let F : ℝ → ℝ := fun u => u ^ 3 * (deriv ψ u) ^ 2
  have hderiv_zero {u : ℝ} (hu : b < u) : deriv ψ u = 0 := by
    have hu0 : 0 < u := by linarith
    have hφ0 : φ =ᶠ[𝓝 u] fun _ => 0 := by
      refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) ?_
      intro x hx
      apply hs
      intro hxI
      exact (not_lt_of_ge hxI.2) hx
    have hψ0 : ψ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hφ0, isOpen_Ioi.mem_nhds hu0] with x hx hx0
      dsimp only [ψ]
      rw [hx]
      simp
    simpa using hψ0.deriv_eq
  have hpoint : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), E u ≤ Real.exp 2 * F u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    by_cases hu1 : u ≤ 1
    · dsimp only [E, F]
      exact riesz_energy_integrand_le_exp_two (N := N) (alpha := alpha)
        (beta := beta) hN halpha.le halphaN hu0 hu1 (deriv ψ u)
    · have hub : b < u := lt_of_le_of_lt hb1 (lt_of_not_ge hu1)
      have hd : deriv ψ u = 0 := hderiv_zero hub
      dsimp only [E, F]
      rw [hd]
      ring_nf
      positivity
  have hmono : (∫ u in Set.Ioi (0 : ℝ), E u) ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp 2 * F u := by
    apply integral_mono_ae hIntE (hIntF.const_mul (Real.exp 2))
    exact hpoint
  have hEq := riesz_contour_norm_eq_energy (N := N) (α := alpha)
    (β := beta) (a := a) (b := b) hN ha hφ hs
  dsimp only at hEq
  change (∫ t : ℝ, ‖UH (fun y : ℝ => (rieszAngularProfile N alpha beta φ y : ℂ))
      (onLine alpha t)‖ ^ 2) +
    (∫ t : ℝ, ‖UH (fun y : ℝ => (rieszAngularProfile N alpha beta φ y : ℂ))
      (onLine beta t)‖ ^ 2) ≤
    (Real.exp 2 / (2 * Real.pi)) *
      ∫ u in Set.Ioi (0 : ℝ),
        u ^ 3 * (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2
  rw [hEq]
  change (1 / (2 * Real.pi)) * (∫ u in Set.Ioi (0 : ℝ), E u) ≤
    (Real.exp 2 / (2 * Real.pi)) * (∫ u in Set.Ioi (0 : ℝ), F u)
  have hconst : (∫ u in Set.Ioi (0 : ℝ), Real.exp 2 * F u)
      = Real.exp 2 * ∫ u in Set.Ioi (0 : ℝ), F u := by
    rw [integral_const_mul]
  rw [hconst] at hmono
  calc
    (1 / (2 * Real.pi)) * ∫ u in Set.Ioi (0 : ℝ), E u
        ≤ (1 / (2 * Real.pi)) * (Real.exp 2 * ∫ u in Set.Ioi (0 : ℝ), F u) := by
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (Real.exp 2 / (2 * Real.pi)) * ∫ u in Set.Ioi (0 : ℝ), F u := by ring


/-- The unweighted Dirichlet energy of the Riesz window is integrable on the
positive half-line for a smooth compactly supported window. -/
lemma riesz_energy_integrable {N alpha beta a b : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    Integrable (fun u : ℝ =>
      u ^ 3 * (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let ψ : ℝ → ℝ := fun x => φ x / Real.sqrt x
  let G : ℝ → ℝ := fun u => u ^ 3 * (deriv ψ u) ^ 2
  have hψ : ContDiffOn ℝ 2 ψ (Set.Ioi (0 : ℝ)) := by
    dsimp only [ψ]
    have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.sqrt x) (Set.Ioi (0 : ℝ)) := by
      apply ContDiffOn.sqrt (f := fun x : ℝ => x)
      · fun_prop
      · intro x hx
        exact ne_of_gt (show 0 < x from hx)
    have hdiv := hφ.contDiffOn.div hsqrt (by
      intro x hx
      exact (Real.sqrt_pos.mpr hx).ne')
    exact hdiv.of_le (by norm_num)
  have hd : ContinuousOn (deriv ψ) (Set.Ioi (0 : ℝ)) := by
    exact hψ.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hG : ContinuousOn G (Set.Icc a b) := by
    have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
      intro x hx
      exact lt_of_lt_of_le ha hx.1
    have hcont : ContinuousOn G (Set.Ioi (0 : ℝ)) := by
      dsimp only [G]
      exact (continuousOn_id.pow 3).mul (hd.pow 2)
    exact hcont.mono hsub
  have hGIcc : IntegrableOn G (Set.Icc a b) := hG.integrableOn_Icc
  have hzero : ∀ u : ℝ, u ∉ Set.Icc a b → G u = 0 := by
    intro u hu
    have hnot : ¬ (a ≤ u ∧ u ≤ b) := by simpa [Set.mem_Icc] using hu
    have hφ0 : φ =ᶠ[𝓝 u] fun _ => 0 := by
      by_cases hua : u < a
      · refine Filter.Eventually.mono (isOpen_Iio.mem_nhds hua) ?_
        intro x hx
        apply hs
        intro hxI
        exact (not_le_of_gt hx) hxI.1
      · have haule : a ≤ u := le_of_not_gt hua
        have hbu : b < u := by
          by_contra h
          exact hnot ⟨haule, le_of_not_gt h⟩
        refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hbu) ?_
        intro x hx
        apply hs
        intro hxI
        exact (not_le_of_gt hx) hxI.2
    have hψ0 : ψ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hφ0] with x hx
      dsimp only [ψ]
      rw [hx]
      simp
    have hderiv : deriv ψ u = 0 := by
      simpa using hψ0.deriv_eq
    dsimp only [G]
    rw [hderiv]
    ring
  have hsupp : Function.support G ⊆ Set.Icc a b := by
    intro u hu
    by_contra h
    exact hu (hzero u h)
  exact (hGIcc.mono_set (by
    intro x hx
    exact hsupp hx.2)).of_inter_support measurableSet_Ioi


/-- The integrated Proposition 7.4 bound with the unweighted energy integral
discharged by smooth compact support. -/
theorem riesz_contour_norm_le_exp_two_of_smooth
    {N alpha beta a b : ℝ} {φ : ℝ → ℝ}
    (hN : 0 < N) (halpha : 0 < alpha)
    (halphaN : N ^ (2 * alpha) ≤ Real.exp 2)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0)
    (hIntE : Integrable (fun u : ℝ =>
      (N * u) ^ (2 * alpha) * u ^ 3 /
        (1 + (N * u) ^ (-2 * (beta - alpha))) *
        (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    let f := fun y : ℝ => (rieszAngularProfile N alpha beta φ y : ℂ)
    (∫ t : ℝ, ‖UH f (onLine alpha t)‖ ^ 2) +
      (∫ t : ℝ, ‖UH f (onLine beta t)‖ ^ 2)
      ≤ (Real.exp 2 / (2 * Real.pi)) *
          ∫ u in Set.Ioi (0 : ℝ),
            u ^ 3 * (deriv (fun x : ℝ => φ x / Real.sqrt x) u) ^ 2 := by
  exact riesz_contour_norm_le_exp_two (N := N) (alpha := alpha)
    (beta := beta) (a := a) (b := b) hN halpha halphaN ha hab hb1 hφ hs hIntE
    (riesz_energy_integrable (N := N) (alpha := alpha) (beta := beta)
      (a := a) (b := b) hN ha hab hb1 hφ hs)

end BandCollapse