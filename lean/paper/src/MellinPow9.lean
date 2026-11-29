import MellinPow8

namespace BandCollapse

open MeasureTheory

/-- **The inner `u`-integral of Ctilde0 in single-contour form.**

  ∫_{0<u<r} (r-u)^(w-1) phi(u) du
    = (1/2pi) ∫_t PhiTilde(s) * (r^(w-1/2-s) B(1/2-s, w)),   s = sigma + it,

where `phi(u) = u^(-1/2) Phi(u)`.  Chain: insert phi_eq_contour pointwise, pull the
`u`-dependent coefficient into the `t`-integral (pull_inner), exchange (`inner_swap`), and
evaluate the inner Beta integral (inner_beta_step). -/
theorem inner_eq_beta_contour {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) :
    (∫ u in Set.Ioo (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((((Real.sqrt u : ℝ) : ℂ))⁻¹ * Φ u))
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Complex.betaIntegral (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
  have hphi : ∀ u ∈ Set.Ioo (0 : ℝ) r,
      (((Real.sqrt u : ℝ) : ℂ))⁻¹ * Φ u
        = (1 / (2 * Real.pi)) * ∫ t : ℝ,
            ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro u hu
    exact phi_eq_contour (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) hu.1 hσ hMΦ hcont hM₂
      hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
  have hcongr : (∫ u in Set.Ioo (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((((Real.sqrt u : ℝ) : ℂ))⁻¹ * Φ u))
      = ∫ u in Set.Ioo (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((1 / (2 * Real.pi)) *
          ∫ t : ℝ, ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo ?_
    intro u hu
    exact congrArg (fun z => (((r - u : ℝ)) : ℂ) ^ (w - 1) * z) (hphi u hu)
  rw [hcongr]
  have hstep1 : (∫ u in Set.Ioo (0 : ℝ) r,
        (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((1 / (2 * Real.pi)) *
          ∫ t : ℝ, ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
      = (1 / (2 * Real.pi)) * ∫ u in Set.Ioo (0 : ℝ) r,
          (((r - u : ℝ)) : ℂ) ^ (w - 1) * ∫ t : ℝ,
            ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [show (fun u : ℝ => (((r - u : ℝ)) : ℂ) ^ (w - 1) * ((1 / (2 * Real.pi)) *
          ∫ t : ℝ, ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
        = (fun u : ℝ => (1 / (2 * Real.pi)) * ((((r - u : ℝ)) : ℂ) ^ (w - 1) *
          ∫ t : ℝ, ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))) from by
      funext u
      ring]
    rw [← MeasureTheory.integral_const_mul]
  rw [hstep1]
  congr 1
  have hpull := pull_inner (c := fun u : ℝ => (((r - u : ℝ)) : ℂ) ^ (w - 1))
    (g := fun t u => ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
      * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) (r := r)
  rw [hpull]
  have hswap := inner_swap (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) (w := w) (r := r)
    hr hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd' hσ2 hw
  have hswap' : (∫ t : ℝ, ∫ u in Set.Ioo (0 : ℝ) r,
      (((r - u : ℝ)) : ℂ) ^ (w - 1) * (((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
        * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
    = ∫ u in Set.Ioo (0 : ℝ) r, ∫ t : ℝ,
      (((r - u : ℝ)) : ℂ) ^ (w - 1) * (((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
        * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa only [mul_assoc] using hswap
  rw [← hswap']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hstep := inner_beta_step (s := (σ : ℂ) + (t : ℂ) * Complex.I) (w := w) (r := r) hr
    (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
  refine Eq.trans ?_ hstep
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  ring

end BandCollapse
