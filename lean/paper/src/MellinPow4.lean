import MellinPow3

namespace BandCollapse

open MeasureTheory

/-- **Mixed power on `Ioc 0 r`** (the endpoint `r` adjoined by nullity). -/
theorem integrableOn_rpow_mul_sub_rpow_Ioc {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => (r - u) ^ a * u ^ b) (Set.Ioc (0 : ℝ) r) := by
  have hIoo := integrableOn_rpow_mul_sub_rpow (a := a) (b := b) ha hb hr
  have hnull : IntegrableOn (fun u : ℝ => (r - u) ^ a * u ^ b) ({r} : Set ℝ) :=
    MeasureTheory.IntegrableOn.of_measure_zero (by simp)
  have h := hIoo.union hnull
  have hset : Set.Ioo (0 : ℝ) r ∪ ({r} : Set ℝ) = Set.Ioc (0 : ℝ) r := by
    ext u
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, h2.le⟩
      · rw [h]
        exact ⟨hr, le_rfl⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h' | h'
      · exact Or.inl ⟨h1, h'⟩
      · exact Or.inr h'
  rw [hset] at h
  exact h

/-- **The product dominating function is integrable** on `R x (0,r]`: the `u`-factor is the
mixed power, the `t`-factor is the quadratic decay weight. -/
theorem joint_dominated_integrable {a b C r : ℝ} (ha : -1 < a) (hb : -1 < b) (_hC : 0 ≤ C)
    (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => ((r - p.2) ^ a * p.2 ^ b) * (C / (1 + p.1 ^ 2)))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) r))) := by
  have hu : Integrable (fun u : ℝ => (r - u) ^ a * u ^ b)
      (volume.restrict (Set.Ioc (0 : ℝ) r)) := integrableOn_rpow_mul_sub_rpow_Ioc ha hb hr
  have ht : Integrable (fun t : ℝ => C / (1 + t ^ 2)) := by
    have h := integrable_inv_one_add_sq.const_mul C
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hprod := Integrable.mul_prod ht hu
  refine hprod.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [mul_comm]

end BandCollapse
