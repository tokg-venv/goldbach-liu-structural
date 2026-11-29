import MellinJoint6b
import MellinContinuous
import Mathlib.Analysis.MellinInversion

namespace BandCollapse

open MeasureTheory

/-- **Mellin convergence for a window-supported function.**  For every complex exponent `s` the
function `t ↦ t^(s-1) Φ(t)` is integrable on `(0,∞)`: `t^(s-1) Φ(t)` is dominated by
`2C/(1+t²)` (the window bound `norm_cpow_mul_Phi_le'`), which is integrable on the halfline. -/
theorem mellinConvergent_of_window {Φ : ℝ → ℂ} {MΦ : ℝ} {s : ℂ}
    (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) :
    MellinConvergent Φ s := by
  have hz : (s - 1).re = s.re - 1 := by simp
  have hbound := norm_cpow_mul_Phi_le' (Φ := Φ) (MΦ := MΦ) (η := s.re) hMΦ hsupp hz
  have hlog : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi (0 : ℝ)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := by
      intro x hx
      simpa using ne_of_gt hx
    simpa only [Function.comp_def] using
      (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono hsub))
  have hc : ContinuousOn (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s - 1)))
      (Set.Ioi (0 : ℝ)) := by
    refine Complex.continuous_exp.comp_continuousOn ?_
    exact ContinuousOn.congr (hlog.mul continuousOn_const) (by intro t ht; rfl)
  have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) :=
    hc.congr (fun t ht => cpow_ofReal_of_pos ht (s - 1))
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) • Φ t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((hcpow.mul hcont.continuousOn).aestronglyMeasurable measurableSet_Ioi)
  have hg : Integrable
      (fun t : ℝ => 2 * (MΦ * max ((1 / 3 : ℝ) ^ (s.re - 1)) ((2 / 3 : ℝ) ^ (s.re - 1)))
        / (1 + t ^ 2)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_inv_one_add_sq_restrict _
  have hb : ∀ t : ℝ, ‖(t : ℂ) ^ (s - 1) • Φ t‖
      ≤ 2 * (MΦ * max ((1 / 3 : ℝ) ^ (s.re - 1)) ((2 / 3 : ℝ) ^ (s.re - 1)))
        / (1 + t ^ 2) := by
    intro t
    simpa only [smul_eq_mul] using hbound t
  exact hg.mono' hmeas (Filter.Eventually.of_forall hb)

/-- **Vertical integrability of `mellin Φ` on the line `Re = σ`.**  Quadratic decay
(`norm_mellin_sq_decay`) makes `y ↦ mellin Φ (σ + iy)` integrable. -/
theorem verticalIntegrable_mellin_of_window {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ}
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    Complex.VerticalIntegrable (mellin Φ) σ := by
  obtain ⟨C₂, hC₂⟩ := norm_mellin_sq_decay (Φ := Φ) (M₂ := M₂) (u := σ)
    hσ hM₂ hsupp₂ hsupp hsupp' hdiff hcd hdiff' hcd'
  have hmeas : AEStronglyMeasurable (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
      volume := aestronglyMeasurable_mellin_vertical (Φ := Φ) (c := σ / 2) (M := MΦ)
    (by positivity) hsupp hcont hMΦ (by linarith)
  have hg : Integrable (fun t : ℝ => C₂ / (1 + t ^ 2)) := by
    have h := integrable_inv_one_add_sq.const_mul C₂
    simpa only [div_eq_mul_inv, mul_comm] using h
  exact hg.mono' hmeas (Filter.Eventually.of_forall hC₂)

/-- **Mellin inversion for a window-supported function**, the step that (7.8) needs:

  Φ(u) = mellinInv σ (mellin Φ) u   (u > 0)

with `mellinInv σ f x = (1/2π) ∫ y, x^(-(σ+iy)) f(σ+iy)`.  Both convergence hypotheses are the
two lemmas above, continuity at `u > 0` is `hcont`. -/
theorem mellinInversion_of_window {Φ : ℝ → ℂ} {M₂ MΦ σ : ℝ}
    (hσ : 0 < σ) (hMΦ : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (hcont : Continuous Φ)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ)))
    {u : ℝ} (hu : 0 < u) :
    mellinInv σ (mellin Φ) u = Φ u :=
  mellinInv_mellin_eq σ Φ hu (mellinConvergent_of_window hMΦ hsupp hcont)
    (verticalIntegrable_mellin_of_window hσ hMΦ hcont hM₂ hsupp₂ hsupp hsupp' hdiff hcd
      hdiff' hcd') hcont.continuousAt

end BandCollapse
