import MellinPow10
import MellinModelC2
import MellinModelC3

namespace BandCollapse

open MeasureTheory

/-- **Pulling a coefficient into the `t`-integral over an arbitrary measurable set.** -/
theorem pull_inner_set {c : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ u in s, c u * ∫ t : ℝ, g t u) = ∫ u in s, ∫ t : ℝ, c u * g t u := by
  refine MeasureTheory.setIntegral_congr_fun hs (fun u hu => ?_)
  exact (MeasureTheory.integral_const_mul (c u) (fun t => g t u)).symm

/-- **`Ctilde0` in single-contour form** (with the second-exchange integrability `hj` as an
explicit hypothesis):

  Ctilde0(w) = (1/2pi) ∫_t PhiTilde(s) PhiTilde(w-s) B(1/2-s, w) dt,   s = sigma + it.

The integrand of the exchange is `F r t = phi(r) * (PhiTilde(s) * (r^(w-1/2-s) * B(s,w)))` on
`(volume.restrict (Ioi 0)).prod volume`. -/
theorem mellin_C0C_contour {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ} {w : ℂ}
    (hint : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.1 : ℂ) ^ (w - 1)) * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) (p.2 - p.1))
          * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) p.2) else 0)
      (volume.prod volume))
    (hj : Integrable (Function.uncurry (fun r (t : ℝ) =>
        ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w))))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hσ : 1 ≤ σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    (hσ2 : σ < 1 / 2) (hw : 0 < w.re) :
    mellin (C0C ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u))) w
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
  rw [mellin_C0C_rewrite (φ := ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u))) hint]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ u in Set.Ioc (0 : ℝ) r,
          (((r - u : ℝ)) : ℂ) ^ (w - 1) * (((Real.sqrt u : ℝ) : ℂ)⁻¹ * Φ u))
        = (1 / (2 * Real.pi)) * ∫ t : ℝ,
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
              * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
    intro r hr
    exact inner_eq_beta_contour_Ioc hr hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff'
      hcd' hσ2 hw
  have hstep2 : (∫ r in Set.Ioi (0 : ℝ),
        ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
          * ∫ u in Set.Ioc (0 : ℝ) r,
            (((r - u : ℝ)) : ℂ) ^ (w - 1) * (((Real.sqrt u : ℝ) : ℂ)⁻¹ * Φ u))
      = ∫ r in Set.Ioi (0 : ℝ),
        ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
          * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
              * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
                * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    exact congrArg (fun z => ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r * z) (hinner r hr)
  rw [hstep2]
  have hconst : (fun r : ℝ => ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
        * ((1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w)))
      = (fun r : ℝ => (1 / (2 * Real.pi)) * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
        * ∫ t : ℝ, mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w))) := by
    funext r
    ring
  rw [hconst, MeasureTheory.integral_const_mul]
  rw [pull_inner_set (c := ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u))) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (g := fun t r => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
        * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w))]
  congr 1
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun r (t : ℝ) => ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w))) hj
  rw [hswap]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have houter := outer_eq_mellin (Φ := Φ) (s := (σ : ℂ) + (t : ℂ) * Complex.I) (w := w)
  have hkey : (∫ r in Set.Ioi (0 : ℝ), ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
        * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
            * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w)))
      = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
          * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
    have h1 : (∫ r in Set.Ioi (0 : ℝ), ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
          * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))))
        = mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I)) := houter
    calc (∫ r in Set.Ioi (0 : ℝ), ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
          * (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w)))
        = ∫ r in Set.Ioi (0 : ℝ), (mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w
              * (((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
                * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))))) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
          ring
      _ = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w
              * ∫ r in Set.Ioi (0 : ℝ), ((fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) r
                * ((r : ℂ) ^ (w - 1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)))) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w
              * mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
          rw [h1]
      _ = mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
            * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
              * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := by
          ring
  exact hkey

end BandCollapse
