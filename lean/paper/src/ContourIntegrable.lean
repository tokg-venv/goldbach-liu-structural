import Mathlib

namespace BandCollapse

open MeasureTheory

/-- **`1/x^2 + 1/y^2` dominates `1/(xy)`.** -/
theorem inv_mul_le_inv_sq_add_inv_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / (x * y) ≤ 1 / x ^ 2 + 1 / y ^ 2 := by
  have h : (0 : ℝ) < x * y := mul_pos hx hy
  rw [div_add_div _ _ (ne_of_gt (pow_pos hx 2)) (ne_of_gt (pow_pos hy 2))]
  rw [div_le_div_iff₀ h (by positivity)]
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

/-- **`t ↦ (1 + |t|)^-2` is integrable.** -/
theorem integrable_inv_one_add_abs_sq :
    Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) := by
  have hbase : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards with t
  have h1 : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [sq_abs]
    nlinarith [abs_nonneg t]
  have h2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h3 : (0 : ℝ) < (1 + |t|) ^ 2 := by positivity
  rw [inv_le_inv₀ h3 h2]
  exact h1

/-- **A.e. `O(1/((1+|t|)(1+|t-a|)))` bound gives integrability.**  This is the shape the
contour integrand really has: the two Mellin factors each give `1/(1+|t|)` after one
integration by parts, and the two factors cannot vanish simultaneously. -/
theorem integrable_of_ae_le_inv_mul {F : ℝ → ℂ} {C a : ℝ}
    (hmeas : AEStronglyMeasurable F volume)
    (hF : ∀ᵐ t : ℝ ∂volume,
      ‖F t‖ ≤ C / ((1 + |t|) * (1 + |t - a|))) :
    Integrable F := by
  have hsplit : ∀ᵐ t : ℝ ∂volume,
      ‖F t‖ ≤ C * ((1 + |t|) ^ 2)⁻¹ + C * ((1 + |t - a|) ^ 2)⁻¹ := by
    filter_upwards [hF] with t ht
    have hx : (0 : ℝ) < 1 + |t| := by positivity
    have hy : (0 : ℝ) < 1 + |t - a| := by positivity
    have hkey : 1 / ((1 + |t|) * (1 + |t - a|))
        ≤ 1 / (1 + |t|) ^ 2 + 1 / (1 + |t - a|) ^ 2 := inv_mul_le_inv_sq_add_inv_sq hx hy
    have hC : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (ht.trans (by positivity))
    calc ‖F t‖ ≤ C / ((1 + |t|) * (1 + |t - a|)) := ht
      _ = C * (1 / ((1 + |t|) * (1 + |t - a|))) := by ring
      _ ≤ C * (1 / (1 + |t|) ^ 2 + 1 / (1 + |t - a|) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hkey hC
      _ = C * ((1 + |t|) ^ 2)⁻¹ + C * ((1 + |t - a|) ^ 2)⁻¹ := by
          rw [mul_add]
          congr 2 <;> rw [one_div]
  have h1 : Integrable (fun t : ℝ => C * ((1 + |t|) ^ 2)⁻¹) :=
    integrable_inv_one_add_abs_sq.const_mul C
  have h2 : Integrable (fun t : ℝ => C * ((1 + |t - a|) ^ 2)⁻¹) := by
    have := integrable_inv_one_add_abs_sq.comp_sub_right a
    simpa only [mul_comm] using this.const_mul C
  exact (h1.add h2).mono' hmeas hsplit

end BandCollapse
