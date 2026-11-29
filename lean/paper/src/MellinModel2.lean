import MellinModel

namespace BandCollapse

open MeasureTheory

/-- **The substitution `u = r - y` in the convolution `C0`.**

  C0 phi y = INT_0^inf phi(u) phi(u+y) du = INT_y^inf phi(r-y) phi(r) dr.

This is the first step of the (7.8) computation for Ctilde0: it turns the convolution into an
integral over the region `r > y`, where the inner Beta integral of (7.7) can act. -/
theorem C0_eq_translate {φ : ℝ → ℝ} (y : ℝ) :
    C0 φ y = ∫ r in Set.Ioi y, φ (r - y) * φ r := by
  unfold C0
  have hmp : MeasurePreserving (fun r : ℝ => -y + r) (volume : Measure ℝ) volume :=
    MeasureTheory.measurePreserving_add_left volume (-y)
  have hemb : MeasurableEmbedding (fun r : ℝ => -y + r) :=
    (MeasurableEquiv.addLeft (-y)).measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb (fun u : ℝ => φ u * φ (u + y)) (Set.Ioi (0 : ℝ))
  rw [show (fun r : ℝ => -y + r) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi y by
    ext r
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith] at h
  simpa only [show ∀ r : ℝ, -y + r + y = r by intro r; ring,
    show ∀ x : ℝ, y + (x + -y) = x by intro x; ring, sub_eq_add_neg, add_comm] using h.symm

end BandCollapse
