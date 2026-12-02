import BandVanishing
import Mathlib

/-!
# The weighted band-limited vanishing: `H(n) = 0` for `n > e^Ξ`

`BandVanishing.lean` proves the vanishing of

  `H(n) = ∫_t n^{-(σ+it)} g(t) / (1+σ+it) dt`

**under the hypothesis that the weighted function `t ↦ g(t)/(1+σ+it)` is itself
band-limited**.  That hypothesis is not what the paper assumes, and in fact it is
false for a band-limited `g`: multiplying by `1/(1+σ+it)` smears frequencies.

The paper's argument uses the specific structure of the weight.  For `Re r > 0`,

  `1/r = ∫_0^∞ e^{-ru} du`,

so with `r = 1+σ+it`,

  `∫_t g(t) e^{-iξt}/(1+σ+it) dt
     = ∫_t ∫_0^∞ g(t) e^{-iξt} e^{-u(1+σ+it)} du dt
     = ∫_0^∞ e^{-(1+σ)u} (∫_t g(t) e^{-i(ξ+u)t} dt) du`

by Fubini, and the inner integral vanishes for every `u > 0` because `ξ+u > Ξ`.
The shift `u ≥ 0` moves the frequency in the *positive* direction only, which is
exactly why the weight does not destroy the vanishing at frequency `ξ > Ξ`.

This module formalises that argument:

* `laplace_integral`: `∫_0^∞ e^{-ru} du = 1/r` for `0 < Re r`;
* `inv_one_add_eq_laplace`: the pointwise weight identity;
* `Hweighted_eq_zero_of_integrable`: the vanishing, assuming only `g ∈ L¹`,
  `g` continuous-band-limited in the sense of `FourierSupported`, and `σ > -1`.

The Fubini step uses `MeasureTheory.integral_integral_swap` on
`(volume.restrict (Ioi 0)).prod volume`; the joint kernel is dominated by
`e^{-(1+σ)u} ‖g t‖`, a product of integrable functions.

Nothing here uses GRH or Lemma 3.4.
-/

open MeasureTheory Filter
open scoped Topology

namespace BandCollapse

/-! ## The complex Laplace integral -/

/-- Norm of the Laplace kernel: `‖e^{-ru}‖ = e^{-Re(r) u}`. -/
lemma norm_exp_neg_mul_complex (r : ℂ) (u : ℝ) :
    ‖Complex.exp (-(r * (u : ℂ)))‖ = Real.exp (-r.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- `e^{-ru} → 0` along `u → +∞` when `Re r > 0`. -/
lemma tendsto_exp_neg_mul_atTop {r : ℂ} (hr : 0 < r.re) :
    Tendsto (fun u : ℝ => Complex.exp (-(r * (u : ℂ)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun u : ℝ => r.re * u) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id
  have h2 : Tendsto (fun u : ℝ => -r.re * u) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
  have h3 : Tendsto (fun u : ℝ => Real.exp (-r.re * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  exact h3.congr (fun u => (norm_exp_neg_mul_complex r u).symm)

/-- **The complex Laplace integral.**  For `0 < Re r`,

  `∫_0^∞ e^{-ru} du = 1/r`. -/
theorem laplace_integral {r : ℂ} (hr : 0 < r.re) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (-(r * (u : ℂ))) = r⁻¹ := by
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr
    exact absurd hr (by simp)
  -- an antiderivative of the integrand
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ => -(r⁻¹) * Complex.exp (-(r * (u : ℂ))))
        (Complex.exp (-(r * (x : ℂ)))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => (-r) * (u : ℂ)) (-r * 1) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-r)
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (-(r * (u : ℂ))))
        (Complex.exp (-(r * (x : ℂ))) * (-r)) x := by
      simpa [mul_comm] using h1.cexp
    have h3 := h2.const_mul (-(r⁻¹))
    convert h3 using 1
    field_simp
  -- integrability of the integrand
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-(r * (u : ℂ)))) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun u : ℝ => Real.exp (-r.re * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith : -r.re < 0) 0
    refine Integrable.mono' hbase ?_ ?_
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards with u
      rw [norm_exp_neg_mul_complex]
  have hlim : Tendsto (fun u : ℝ => -(r⁻¹) * Complex.exp (-(r * (u : ℂ)))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hr).const_mul (-(r⁻¹))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun u : ℝ => -(r⁻¹) * Complex.exp (-(r * (u : ℂ))))
    (f' := fun u : ℝ => Complex.exp (-(r * (u : ℂ)))) (m := 0) hderiv hint hlim
  simpa using h

/-- **The weight as a Laplace integral:** `1/(1+σ+it) = ∫_0^∞ e^{-u(1+σ+it)} du`. -/
lemma inv_one_add_eq_laplace (σ : ℝ) (hσ : -1 < σ) (t : ℝ) :
    (1 + (σ : ℂ) + (t : ℂ) * Complex.I)⁻¹
      = ∫ u : ℝ in Set.Ioi 0,
          Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
  have hre : (1 + (σ : ℂ) + (t : ℂ) * Complex.I).re = 1 + σ := by
    simp [Complex.add_re, Complex.mul_re]
  exact (laplace_integral (r := 1 + (σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; linarith)).symm

/-! ## The vanishing -/

/-- **The weighted band-limited vanishing.**  If `g` is integrable, band-limited
with frequency support in `[-Ξ, Ξ]`, and `σ > -1`, then

  `∫_t n^{-(σ+it)} g(t)/(1+σ+it) dt = 0`  whenever `n > e^Ξ`.

This is the paper's `H(n) = 0`, with the weight `1/(1+s)` handled by the Laplace
representation rather than assumed away. -/
theorem Hweighted_eq_zero_of_integrable {Ξ σ : ℝ} {g : ℝ → ℂ}
    (hσ : -1 < σ) (hgint : Integrable g) (hg : FourierSupported Ξ g)
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    Hweighted σ g n = 0 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos Ξ) hn
  set ξ : ℝ := Real.log (n : ℝ) with hξdef
  have hξ : Ξ < ξ := by
    rw [hξdef]
    exact (Real.lt_log_iff_exp_lt hnpos).mpr hn
  -- the joint kernel
  set F : ℝ → ℝ → ℂ := fun u t =>
    Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ))) *
      (g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))) with hF
  -- domination by a product of integrable functions
  have hmaj : Integrable (fun z : ℝ × ℝ => Real.exp (-(1 + σ) * z.1) * ‖g z.2‖)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-(1 + σ) * u))
        (volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi (by linarith : -(1 + σ) < 0) 0
    have h2 : Integrable (fun t : ℝ => ‖g t‖) volume := hgint.norm
    exact h1.mul_prod h2
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine Integrable.mono' hmaj ?_ ?_
    · have hc1 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (-((1 + (σ : ℂ)) * (z.1 : ℂ)))) := by fun_prop
      have hc2 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (-(Complex.I * (((ξ + z.1 : ℝ)) : ℂ) * (z.2 : ℂ)))) := by fun_prop
      have hg' : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.2)
          ((volume.restrict (Set.Ioi 0)).prod volume) :=
        hgint.aestronglyMeasurable.comp_snd
      exact hc1.aestronglyMeasurable.mul (hg'.mul hc2.aestronglyMeasurable)
    · filter_upwards with z
      obtain ⟨u, t⟩ := z
      have h1 : ‖Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))‖ = Real.exp (-(1 + σ) * u) := by
        simpa using norm_exp_neg_mul_complex (1 + (σ : ℂ)) u
      have h2 : ‖Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ))).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero]
      rw [Function.uncurry_apply_pair, hF, norm_mul, norm_mul, h1, h2, mul_one]
  have hswap := integral_integral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume) (f := F) hint
  -- the inner `u`-integral reproduces the weight
  have hleft : (∫ t : ℝ, ∫ u : ℝ in Set.Ioi 0, F u t)
      = ∫ t : ℝ, g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
          / (1 + (σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine integral_congr_ae ?_
    filter_upwards with t
    have hpoint : ∀ u : ℝ, F u t
        = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
          * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
      intro u
      simp only [hF]
      have hexp : Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))
            * Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))
          = Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
            * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))
            * (g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ))))
          = g t * (Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))
              * Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))) := by ring
        _ = g t * (Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
              * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) := by rw [hexp]
        _ = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
              * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by ring
    calc ∫ u : ℝ in Set.Ioi 0, F u t
        = ∫ u : ℝ in Set.Ioi 0,
            (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
              * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => hpoint u)
      _ = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
            * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
          rw [integral_const_mul]
      _ = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
            * (1 + (σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
          rw [inv_one_add_eq_laplace σ hσ t]
      _ = g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
            / (1 + (σ : ℂ) + (t : ℂ) * Complex.I) := by
          rw [div_eq_mul_inv]
  -- the inner `t`-integral vanishes
  have hright : (∫ t : ℝ, ∫ u : ℝ in Set.Ioi 0, F u t) = 0 := by
    rw [← hswap]
    have hzero : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∫ t : ℝ, F u t) = 0 := by
      intro u hu
      have hu0 : (0 : ℝ) < u := hu
      have hfac : (∫ t : ℝ, F u t)
          = Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ))) *
            (∫ t : ℝ, g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))) := by
        simp only [hF]
        rw [integral_const_mul]
      rw [hfac]
      have hinner : (∫ t : ℝ, g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ))))
          = 0 := by
        have hgt : Ξ < |ξ + u| := by
          by_cases hΞ : 0 ≤ Ξ
          · have hupos : 0 < ξ + u := by linarith
            rw [abs_of_pos hupos]
            linarith
          · have hΞ' : Ξ < 0 := not_le.mp hΞ
            exact lt_of_lt_of_le hΞ' (abs_nonneg _)
        exact hg _ hgt
      rw [hinner, mul_zero]
    calc ∫ u : ℝ in Set.Ioi 0, ∫ t : ℝ, F u t
        = ∫ u : ℝ in Set.Ioi 0, 0 := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => hzero u hu)
      _ = 0 := integral_zero _ _
  -- assemble
  unfold Hweighted
  rw [show (fun t : ℝ => (n : ℂ) ^ (-(σ + (t : ℂ) * Complex.I)) * g t
        / (1 + (σ : ℂ) + (t : ℂ) * Complex.I))
      = fun t : ℝ => (n : ℂ) ^ (-σ : ℂ) *
          (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
            / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)) from ?_]
  · rw [integral_const_mul, ← hleft, hright, mul_zero]
  · funext t
    rw [cpow_line_eq σ t (by exact_mod_cast hnpos), hξdef]
    ring_nf

end BandCollapse
