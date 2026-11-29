import MellinModelC

namespace BandCollapse

open MeasureTheory

/-- **`mellin (C0C phi) w` as an outer `phi(r)` times a Beta-shaped inner integral.**

  mellin (C0C phi) w = ∫_{r>0} phi(r) · ∫_{0<u<=r} (r-u)^(w-1) phi(u) du dr.

No coercions are involved (phi is complex-valued), so this is the round-48 rewrite without the
wall: definition of `mellin` (smul = mul), `C0C_eq_translate`, the triangle Fubini, factoring
`phi(r)` out of the inner integral, and `inner_substC`. -/
theorem mellin_C0C_rewrite {φ : ℝ → ℂ} {w : ℂ}
    (hint : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then
        ((p.1 : ℂ) ^ (w - 1)) * φ (p.2 - p.1) * φ p.2 else 0)
      (volume.prod volume)) :
    mellin (C0C φ) w
      = ∫ r in Set.Ioi (0 : ℝ), φ r * ∫ u in Set.Ioc (0 : ℝ) r,
          (((r - u : ℝ)) : ℂ) ^ (w - 1) * φ u := by
  rw [mellin]
  simp only [smul_eq_mul]
  have hC0 : ∀ y : ℝ, C0C φ y = ∫ r in Set.Ioi y, φ (r - y) * φ r := fun y =>
    C0C_eq_translate φ y
  simp only [hC0]
  have hpull : (∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (w - 1)) * ∫ r in Set.Ioi t, φ (r - t) * φ r)
      = ∫ t in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi t,
          ((t : ℂ) ^ (w - 1)) * φ (r - t) * φ r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mul_assoc, MeasureTheory.integral_const_mul]
  rw [hpull, integral_Ioi_integral_Ioi_eq
    (F := fun y r => ((y : ℂ) ^ (w - 1)) * φ (r - y) * φ r) hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [MeasureTheory.integral_mul_const]
  have hinner : (∫ y in Set.Ioc (0 : ℝ) r, ((y : ℂ) ^ (w - 1)) * φ (r - y))
      = ∫ u in Set.Ioc (0 : ℝ) r, (((r - u : ℝ)) : ℂ) ^ (w - 1) * φ u := by
    rw [← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_of_le hr.le]
    exact inner_substC
  rw [hinner, mul_comm]

end BandCollapse
