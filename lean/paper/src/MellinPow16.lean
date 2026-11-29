import MellinPow15
import MellinPow14
import MellinPow10
import MellinPow13
import MellinModelC3

namespace BandCollapse

open MeasureTheory

-- mellin_J0C_contour: Jtilde0 in single-contour form (with the two exchange integrabilities as
-- explicit hypotheses, to be discharged separately)
theorem mellin_J0C_contour {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hint : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.2 : ℂ) ^ (w - 1)) * ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) p.1)
          * ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) (p.2 - p.1)) else 0)
      (((volume : Measure ℝ).prod (volume : Measure ℝ))))
    (hinner : ∀ u : ℝ, 0 < u → Integrable (Function.uncurry (fun v (t : ℝ) =>
        (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * (((v : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)))
    (hj : Integrable (Function.uncurry (fun u (t : ℝ) =>
        ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)))
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    mellin (J0C (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) w
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := by
  rw [mellin_J0C_rewrite (φ := fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) hint]
  have hinner_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ v in Set.Ioi (0 : ℝ),
          (((u + v : ℝ)) : ℂ) ^ (w - 1) * (((Real.sqrt v : ℝ) : ℂ)⁻¹ * Φ v))
        = (1 / (2 * Real.pi)) * ∫ t : ℝ,
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
              * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
                * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                    (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := by
    intro u hu
    exact inner_eq_beta_second hu hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
      (hinner u hu)
  have hstep1 : (∫ u in Set.Ioi (0 : ℝ), ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
        * ∫ v in Set.Ioi (0 : ℝ), (((u + v : ℝ)) : ℂ) ^ (w - 1)
          * (((Real.sqrt v : ℝ) : ℂ)⁻¹ * Φ v))
      = ∫ u in Set.Ioi (0 : ℝ), ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
          * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
              * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
                * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                    (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro u hu
    exact congrArg (fun z => ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u) * z)
      (hinner_eq u hu)
  rw [hstep1]
  have hconst : (fun u : ℝ => ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
        * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w))))
      = (fun u : ℝ => (1 / (2 * Real.pi)) * (((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
        * ∫ t : ℝ, mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))) := by
    funext u
    ring
  rw [hconst, MeasureTheory.integral_const_mul]
  rw [pull_inner_set (c := fun u : ℝ => ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u))
    (g := fun t u => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
        * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
            (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))
    (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi]
  congr 1
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun u (t : ℝ) => ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)))) hj
  rw [hswap]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have houter := outer_eq_mellin (Φ := Φ) (s := (σ : ℂ) + (t : ℂ) * Complex.I) (w := w)
  have hkey : (∫ u in Set.Ioi (0 : ℝ), ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
        * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
            * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w))))
      = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
          * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := by
    have h1 : (∫ u in Set.Ioi (0 : ℝ), ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
          * ((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))))
        = mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I)) := houter
    calc (∫ u in Set.Ioi (0 : ℝ), ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w))))
        = ∫ u in Set.Ioi (0 : ℝ), (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)
              * (((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
                * ((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))))) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          ring
      _ = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)
              * ∫ u in Set.Ioi (0 : ℝ), ((fun r : ℝ => (((Real.sqrt r : ℝ)) : ℂ)⁻¹ * Φ r) u)
                * ((u : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)
              * mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
          rw [h1]
      _ = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                  (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := by
          ring
  exact hkey

end BandCollapse
