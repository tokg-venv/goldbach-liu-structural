import MellinPow10
import MellinPow7
import MellinPow11

namespace BandCollapse

open MeasureTheory

-- inner_eq_beta_second: the inner v-integral of Jtilde0 in single-contour form
theorem inner_eq_beta_second {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ} {u : ℝ}
    (hu : 0 < u) (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hint : Integrable (Function.uncurry (fun v (t : ℝ) =>
        (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))) :
    (∫ v in Set.Ioi (0 : ℝ),
        (((u + v : ℝ)) : ℂ) ^ (w - 1) * (((Real.sqrt v : ℝ) : ℂ)⁻¹ * Φ v))
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := by
  have hphi : ∀ v ∈ Set.Ioi (0 : ℝ),
      (((Real.sqrt v : ℝ)) : ℂ)⁻¹ * Φ v
        = (1 / (2 * Real.pi)) * ∫ t : ℝ,
            ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro v hv
    exact phi_eq_contour (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) hv hσ hMΦ hcont hM₂
      hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
  have hstep1 : (∫ v in Set.Ioi (0 : ℝ),
        (((u + v : ℝ)) : ℂ) ^ (w - 1) * (((Real.sqrt v : ℝ) : ℂ)⁻¹ * Φ v))
      = (∫ v in Set.Ioi (0 : ℝ), (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
            ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro v hv
    exact congrArg (fun z => (((u + v : ℝ)) : ℂ) ^ (w - 1) * z) (hphi v hv)
  rw [hstep1]
  have hstep2 : (∫ v in Set.Ioi (0 : ℝ), (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
          ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
      = (1 / (2 * Real.pi)) * ∫ v in Set.Ioi (0 : ℝ), (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * ∫ t : ℝ, ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [show (fun v : ℝ => (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
            ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
        = (fun v : ℝ => (1 / (2 * Real.pi)) * ((((u + v : ℝ)) : ℂ) ^ (w - 1)
          * ∫ t : ℝ, ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))) from by
      funext v
      ring]
    rw [MeasureTheory.integral_const_mul]
  rw [hstep2]
  congr 1
  have hpull := pull_inner_set (c := fun v : ℝ => (((u + v : ℝ)) : ℂ) ^ (w - 1))
    (g := fun t v => ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
      * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
  rw [hpull]
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun v (t : ℝ) => (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))) hint
  rw [hswap]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hbeta := beta_77_second (s := (σ : ℂ) + (t : ℂ) * Complex.I) (w := w) (r := u) hu
  have hfactor : (∫ v in Set.Ioi (0 : ℝ), (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
      = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * ∫ v in Set.Ioi (0 : ℝ),
            ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * (((u + v : ℝ)) : ℂ) ^ (w - 1)) := by
    rw [show (fun v : ℝ => (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
        = (fun v : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * (((u + v : ℝ)) : ℂ) ^ (w - 1))) from by
      funext v
      ring]
    rw [MeasureTheory.integral_const_mul]
  have hgoal : (∫ v in Set.Ioi (0 : ℝ), (((u + v : ℝ)) : ℂ) ^ (w - 1)
        * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)))
      = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
          * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := by
    have hbeta' : (∫ v in Set.Ioi (0 : ℝ),
          ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * (((u + v : ℝ)) : ℂ) ^ (w - 1))
        = (u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
          * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w) := by
      rw [show (fun v : ℝ => ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * (((u + v : ℝ)) : ℂ) ^ (w - 1))
          = (fun v : ℝ => ((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * ((v : ℂ) + (u : ℂ)) ^ (w - 1)) from by
        funext v
        rw [Complex.ofReal_add]
        ring]
      exact hbeta
    rw [hfactor]
    exact congrArg (fun z => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) * z) hbeta'
  simpa only [mul_assoc] using hgoal

end BandCollapse
