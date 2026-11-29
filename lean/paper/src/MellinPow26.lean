import MellinPow25
import MellinContinuous

namespace BandCollapse

open MeasureTheory

/-- `φ u = u^{-1/2} Φ u` is measurable when `Φ` is. -/
theorem measurable_phi {Φ : ℝ → ℂ} (hΦ : Measurable Φ) :
    Measurable (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) := by
  have hsqrt : Measurable (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)) :=
    Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable
  exact hsqrt.inv.mul hΦ

/-- **Measurability of `t ↦ B(u t, v t)`** for measurable curves `u`, `v`. -/
theorem measurable_beta_both {α : Type*} [MeasurableSpace α] {u v : α → ℂ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun t : α => Beta (u t) (v t)) := by
  have hxg : Measurable (fun p : α × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_snd
  have hgt : Measurable (Function.uncurry (fun t (x : ℝ) =>
      (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (v t - 1))) := by
    have hexp : Measurable (fun p : α × ℝ => u p.1 - 1) :=
      (hu.comp measurable_fst).sub measurable_const
    have hexpv : Measurable (fun p : α × ℝ => v p.1 - 1) :=
      (hv.comp measurable_fst).sub measurable_const
    have h1 : Measurable (fun p : α × ℝ => ((p.2 : ℝ) : ℂ) ^ (u p.1 - 1)) := by
      have hfun : (fun p : α × ℝ => ((p.2 : ℝ) : ℂ) ^ (u p.1 - 1))
          = fun p => if ((p.2 : ℝ) : ℂ) = 0 then (if u p.1 - 1 = 0 then (1 : ℂ) else 0)
              else Complex.exp (Complex.log ((p.2 : ℝ) : ℂ) * (u p.1 - 1)) := by
        funext p
        rw [Complex.cpow_def]
      rw [hfun]
      refine Measurable.ite (hxg (measurableSet_singleton 0)) ?_ ?_
      · exact Measurable.ite (hexp (measurableSet_singleton 0)) measurable_const
          measurable_const
      · exact Complex.measurable_exp.comp ((Complex.measurable_log.comp hxg).mul hexp)
    have hone_sub : Measurable (fun p : α × ℝ => (1 : ℂ) - ((p.2 : ℝ) : ℂ)) :=
      measurable_const.sub hxg
    have h2 : Measurable (fun p : α × ℝ =>
        ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) ^ (v p.1 - 1)) := by
      have hfun : (fun p : α × ℝ => ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) ^ (v p.1 - 1))
          = fun p => if ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) = 0
              then (if v p.1 - 1 = 0 then (1 : ℂ) else 0)
              else Complex.exp (Complex.log ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) * (v p.1 - 1)) := by
        funext p
        rw [Complex.cpow_def]
      rw [hfun]
      refine Measurable.ite (hone_sub (measurableSet_singleton 0)) ?_ ?_
      · exact Measurable.ite (hexpv (measurableSet_singleton 0)) measurable_const
          measurable_const
      · exact Complex.measurable_exp.comp
          ((Complex.measurable_log.comp hone_sub).mul hexpv)
    exact h1.mul h2
  have hstrong : StronglyMeasurable (Function.uncurry (fun t (x : ℝ) =>
      (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (v t - 1))) :=
    hgt.stronglyMeasurable
  have hSs : StronglyMeasurable (fun t : α => ∫ x : ℝ,
      (Function.uncurry (fun t (x : ℝ) =>
        (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (v t - 1))) (t, x)
      ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    have := StronglyMeasurable.integral_prod_right
      (ν := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun t (x : ℝ) => (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (v t - 1)) hstrong
    simpa only [Function.uncurry] using this
  have hfun : (fun t : α => Beta (u t) (v t))
      = fun t => ∫ x : ℝ,
          (Function.uncurry (fun t (x : ℝ) =>
            (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (v t - 1))) (t, x)
          ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    funext t
    rw [Beta, Complex.betaIntegral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [Function.uncurry]
  rw [hfun]
  exact hSs.measurable

/-- **Measurability of the first contour integrand `cA`.** -/
theorem aestronglyMeasurable_cA {Φ : ℝ → ℂ} {σ M : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hσw : 2 * σ = w.re)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) :
    AEStronglyMeasurable (cA Φ σ w) (volume : Measure ℝ) := by
  have hc : 0 < σ / 2 := by positivity
  have h1 : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_mellin_vertical (c := σ / 2) hc hsupp hcont hM (by linarith)
  have h2 : Continuous (fun t : ℝ =>
      mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) :=
    h1.comp (by continuity)
  have hshift : ∀ t : ℝ, w - ((σ : ℂ) + (t : ℂ) * Complex.I)
      = (σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I := by
    intro t
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
  have hu : Measurable (fun t : ℝ => (1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hcc : Continuous (fun t : ℝ => (1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      continuity
    exact hcc.measurable
  have h3 : Measurable (fun t : ℝ => Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) :=
    measurable_beta_both
      (u := fun t : ℝ => (1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) (v := fun _ => w)
      hu measurable_const
  have hfun : cA Φ σ w = fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
        * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := rfl
  rw [hfun]
  have h2' : AEStronglyMeasurable (fun t : ℝ =>
      mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))) (volume : Measure ℝ) := by
    have h2a : AEStronglyMeasurable (fun t : ℝ =>
        mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) (volume : Measure ℝ) :=
      h2.aestronglyMeasurable
    exact h2a.congr (Filter.Eventually.of_forall fun t => by
      show mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)
        = mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
      rw [hshift t])
  exact h1.aestronglyMeasurable.mul (h2'.mul h3.aestronglyMeasurable)

end BandCollapse
