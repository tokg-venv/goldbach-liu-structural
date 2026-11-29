import MellinPow18
import MellinPow13
import MellinPow16

namespace BandCollapse

open MeasureTheory

/-- First contour integrand of `Ctilde0` (Beta factor `B(1/2-s, w)`). -/
noncomputable def cA (Φ : ℝ → ℂ) (σ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
    * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
      * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I)) w)

/-- Contour integrand of `Jtilde0` (Beta factor `B(1/2-s, 1/2+s-w)`). -/
noncomputable def cB (Φ : ℝ → ℂ) (σ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
    * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
      * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
          (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w))

/-- The `s <-> w - s` image of `cA` (Beta factor `B(1/2-w+s, w)`). -/
noncomputable def cAsym (Φ : ℝ → ℂ) (σ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
    * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
      * Beta (1 / 2 - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) w)

/-- **(7.8)**: `Htilde0 = contourRHS`, assembled from the single-contour forms of `Ctilde0`
and `Jtilde0` plus the symmetry `s <-> w-s` on the line `Re w = 2 sigma`. -/
theorem Htilde0_eq_contourRHS {Φ : ℝ → ℂ} {σ : ℝ} {w : ℂ}
    (hf : Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1)
      • C0C (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) t)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : Integrable (fun t : ℝ => (t : ℂ) ^ (w - 1)
      • J0C (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) t)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hC : mellin (C0C (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) w
        = (1 / (2 * Real.pi)) * ∫ t : ℝ, cA Φ σ w t)
    (hJ : mellin (J0C (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u)) w
        = (1 / (2 * Real.pi)) * ∫ t : ℝ, cB Φ σ w t)
    (hA : Integrable (cA Φ σ w) (volume : Measure ℝ))
    (hB : Integrable (cB Φ σ w) (volume : Measure ℝ))
    (hAsym : Integrable (cAsym Φ σ w) (volume : Measure ℝ))
    (hσw : 2 * σ = w.re) :
    Htilde0 (fun u : ℝ => (((Real.sqrt u : ℝ)) : ℂ)⁻¹ * Φ u) w = contourRHS Φ σ w := by
  rw [mellin_H0C hf hg, hC, hJ]
  unfold contourRHS
  have hring : 2 * ((1 / (2 * Real.pi)) * (∫ t : ℝ, cA Φ σ w t))
      - (1 / (2 * Real.pi)) * (∫ t : ℝ, cB Φ σ w t)
      = (1 / (2 * Real.pi)) * (2 * (∫ t : ℝ, cA Φ σ w t) - (∫ t : ℝ, cB Φ σ w t)) := by
    ring
  rw [hring]
  congr 1
  have hsym : (∫ t : ℝ, cA Φ σ w t) = ∫ t : ℝ, cAsym Φ σ w t := by
    simpa only [cA, cAsym] using contourB_symm (Φ := Φ) (σ := σ) (w := w) hσw
  have hsplit : 2 * (∫ t : ℝ, cA Φ σ w t)
      = (∫ t : ℝ, cA Φ σ w t) + (∫ t : ℝ, cA Φ σ w t) := by ring
  rw [hsplit]
  nth_rewrite 2 [hsym]
  have hAadd : Integrable (fun t : ℝ => cA Φ σ w t + cAsym Φ σ w t) (volume : Measure ℝ) :=
    hA.add hAsym
  have hstep2 : (∫ t : ℝ, cA Φ σ w t) + (∫ t : ℝ, cAsym Φ σ w t) - (∫ t : ℝ, cB Φ σ w t)
      = ∫ t : ℝ, cA Φ σ w t + cAsym Φ σ w t - cB Φ σ w t := by
    rw [show (∫ t : ℝ, cA Φ σ w t) + (∫ t : ℝ, cAsym Φ σ w t)
        = ∫ t : ℝ, cA Φ σ w t + cAsym Φ σ w t from
      (MeasureTheory.integral_add hA hAsym).symm]
    exact (MeasureTheory.integral_sub hAadd hB).symm
  rw [hstep2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Kminus, cA, cB, cAsym]
  ring_nf

end BandCollapse
