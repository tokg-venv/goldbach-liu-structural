import MellinModelC2
import MellinModel3

namespace BandCollapse

open MeasureTheory

/-- **Translation substitution on a half line**: `∫_{Ioi u} f = ∫_{Ioi 0} f(u + ·)`. -/
theorem integral_Ioi_comp_add_right {f : ℝ → ℂ} {u : ℝ} :
    (∫ y in Set.Ioi u, f y) = ∫ v in Set.Ioi (0 : ℝ), f (u + v) := by
  have h1 : (∫ y : ℝ, (Set.Ioi u).indicator f y) = ∫ y in Set.Ioi u, f y :=
    MeasureTheory.integral_indicator measurableSet_Ioi
  rw [← h1]
  rw [show (∫ y : ℝ, (Set.Ioi u).indicator f y)
      = ∫ v : ℝ, (Set.Ioi u).indicator f (v + u) from
    (MeasureTheory.integral_add_right_eq_self (fun y : ℝ => (Set.Ioi u).indicator f y) u).symm]
  have hfun : (fun v : ℝ => (Set.Ioi u).indicator f (v + u))
      = (Set.Ioi (0 : ℝ)).indicator (fun v : ℝ => f (u + v)) := by
    funext v
    by_cases hv : (0 : ℝ) < v
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
      rw [Set.indicator_of_mem (by simp only [Set.mem_Ioi]; linarith : v + u ∈ Set.Ioi u)]
      ring_nf
    · push_neg at hv
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith : v + u ∉ Set.Ioi u)]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith : v ∉ Set.Ioi (0 : ℝ))]
  rw [hfun, ← MeasureTheory.integral_indicator measurableSet_Ioi]

/-- **Mellin transform of `J0C` as a double integral over the quadrant**:

  Jtilde0(w) = ∫_u φ u * ∫_v (u+v)^(w-1) φ v.

Proof: pull `y^(w-1)` inside, swap the triangle `{0 < u <= y}` (the reverse direction of
`integral_Ioi_integral_Ioi_eq`), and substitute `y = u + v`. -/
theorem mellin_J0C_rewrite {φ : ℝ → ℂ} {w : ℂ}
    (hint : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.2 : ℂ) ^ (w - 1)) * φ p.1 * φ (p.2 - p.1) else 0)
      (volume.prod volume)) :
    mellin (J0C φ) w
      = ∫ u in Set.Ioi (0 : ℝ), φ u * ∫ v in Set.Ioi (0 : ℝ),
          (((u + v : ℝ)) : ℂ) ^ (w - 1) * φ v := by
  rw [mellin]
  simp only [smul_eq_mul, J0C]
  have hpull : (∫ y in Set.Ioi (0 : ℝ), ((y : ℂ) ^ (w - 1))
        * ∫ u in Set.Ioc (0 : ℝ) y, φ u * φ (y - u))
      = ∫ y in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (0 : ℝ) y,
          ((y : ℂ) ^ (w - 1)) * φ u * φ (y - u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [mul_assoc, MeasureTheory.integral_const_mul]
  rw [hpull]
  rw [← integral_Ioi_integral_Ioi_eq
    (F := fun u y => ((y : ℂ) ^ (w - 1)) * φ u * φ (y - u)) hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [show (fun r : ℝ => (r : ℂ) ^ (w - 1) * φ u * φ (r - u))
      = (fun r : ℝ => ((r : ℂ) ^ (w - 1) * φ (r - u)) * φ u) from
    funext fun r => by ring]
  rw [MeasureTheory.integral_mul_const, mul_comm]
  congr 1
  have hshift := integral_Ioi_comp_add_right (f := fun y : ℝ => (y : ℂ) ^ (w - 1) * φ (y - u))
    (u := u)
  rw [hshift]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [show u + v - u = v from by ring]

end BandCollapse
