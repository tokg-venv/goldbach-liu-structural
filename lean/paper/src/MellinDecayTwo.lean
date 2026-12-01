import MellinIterate
import MellinBound

namespace BandCollapse

open MeasureTheory

/-- **Quadratic decay of `mellin Φ` on a line with `Re z ≥ 1`.**  For `u ≥ 1`,

  ‖mellin Φ (u + i s)‖ ≤ C / (1 + s²)   for every real s,

with `C` depending only on the second derivative bound.  This is what the four-fold exchange
of (7.8) needs: after one Mellin factor is integrated out, the remaining one has to be
integrable in `s` on its own, and `1/(1+s²)` is exactly the shape `integrable_of_le_inv_one_add_sq`
consumes. -/
theorem norm_mellin_sq_decay {Φ : ℝ → ℂ} {M₂ u : ℝ} (hu : 0 < u)
    (hM₂ : ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M₂)
    (hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    ∃ C : ℝ, ∀ s : ℝ, ‖mellin Φ ((u : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C / (1 + s ^ 2) := by
  have hM₂0 : (0 : ℝ) ≤ M₂ := le_trans (norm_nonneg _) (hM₂ 0)
  have hC₂0 : (0 : ℝ) ≤ M₂ * (2 / 3 : ℝ) ^ (u + 1) * (1 / 3) :=
    mul_nonneg (mul_nonneg hM₂0 (Real.rpow_nonneg (by norm_num) _)) (by norm_num)
  set D : ℝ := (min (u ^ 2) 1)⁻¹ with hD
  have hu2 : (0 : ℝ) < u ^ 2 := by positivity
  have hDpos : (0 : ℝ) < min (u ^ 2) 1 := lt_min hu2 zero_lt_one
  have hDnn : (0 : ℝ) ≤ D := inv_nonneg.mpr hDpos.le
  refine ⟨M₂ * (2 / 3 : ℝ) ^ (u + 1) * (1 / 3) * D, ?_⟩
  intro s
  set z : ℂ := (u : ℂ) + (s : ℂ) * Complex.I with hz
  have hzre : z.re = u := by simp [hz]
  have hzim : z.im = s := by simp [hz]
  have hz0 : z ≠ 0 := by
    intro h
    have : z.re = 0 := by rw [h]; simp
    rw [hzre] at this
    linarith
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.add_re, hzre, Complex.one_re] at hre
    simp at hre
    linarith
  rw [mellin_deriv_two hz0 hz1 hsupp hsupp' hdiff hcd hdiff' hcd']
  set Cz : ℝ := M₂ * (2 / 3 : ℝ) ^ (u + 1) * (1 / 3) with hCz
  have hzr2 : (z + 2).re = u + 2 := by simp [hz]
  have hbound : ‖mellin (deriv (deriv Φ)) (z + 2)‖ ≤ Cz := by
    have h := norm_mellin_le (Ψ := deriv (deriv Φ)) (M := M₂) hM₂ hsupp₂ (z := z + 2)
      (by rw [hzr2]; linarith)
    rw [show (z + 2).re - 1 = u + 1 by rw [hzr2]; ring] at h
    exact h
  have hp2 : ‖z‖ ^ 2 = u ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hq2 : ‖z + 1‖ ^ 2 = (u + 1) ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, hzre, hzim]
    simp
    ring
  have hqp : ‖z‖ ≤ ‖z + 1‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by rw [hp2, hq2]; nlinarith
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (norm_nonneg z), abs_of_nonneg (norm_nonneg (z + 1))] using this
  have hp1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hq1 : (0 : ℝ) < ‖z + 1‖ := by
    have h := norm_pos_iff.mpr hz1
    exact h
  have hp0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  have hp0sq : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
  have hstep1 : ‖1 / (z * (z + 1)) * mellin (deriv (deriv Φ)) (z + 2)‖
      ≤ (1 / (‖z‖ * ‖z + 1‖)) * Cz := by
    rw [norm_mul, norm_div, norm_one, norm_mul]
    have hp : (0 : ℝ) ≤ 1 / (‖z‖ * ‖z + 1‖) := by positivity
    exact mul_le_mul_of_nonneg_left hbound hp
  have hp2' : min (u ^ 2) 1 * (1 + s ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [hp2]
    by_cases h : u ^ 2 ≤ 1
    · rw [min_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
    · push Not at h
      rw [min_eq_right h.le]
      nlinarith
  have hpq : (1 : ℝ) / (‖z‖ * ‖z + 1‖) ≤ 1 / (‖z‖ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hp0, norm_nonneg (z + 1), hqp]
  have hfin : (1 : ℝ) / (‖z‖ ^ 2) ≤ D / (1 + s ^ 2) := by
    have h1 : (1 + s ^ 2) ≤ ‖z‖ ^ 2 * D := by
      have h2 : (1 + s ^ 2) ≤ ‖z‖ ^ 2 / min (u ^ 2) 1 := by
        rw [le_div_iff₀ hDpos]
        linarith [hp2']
      simpa [hD, div_eq_mul_inv] using h2
    rw [div_le_div_iff₀ hp0sq hp1]
    simpa [one_mul, mul_comm] using h1
  have hfin2 : (1 / (‖z‖ * ‖z + 1‖)) * Cz ≤ (Cz * D) / (1 + s ^ 2) := by
    calc (1 / (‖z‖ * ‖z + 1‖)) * Cz = Cz * (1 / (‖z‖ * ‖z + 1‖)) := by ring
      _ ≤ Cz * (D / (1 + s ^ 2)) := mul_le_mul_of_nonneg_left (le_trans hpq hfin) hC₂0
      _ = (Cz * D) / (1 + s ^ 2) := by ring
  exact le_trans hstep1 hfin2

end BandCollapse
