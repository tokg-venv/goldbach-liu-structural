import MellinPow16
import MellinModelC

namespace BandCollapse

open MeasureTheory

/-- **Mellin linearity for `2 f - g`** (Mathlib has no such lemma for `mellin`). -/
theorem mellin_two_sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t)
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    mellin (fun t => 2 * f t - g t) s = 2 * mellin f s - mellin g s := by
  unfold mellin
  rw [show (fun t : ℝ => (t : ℂ) ^ (s - 1) • (2 * f t - g t))
      = (fun t : ℝ => (2 : ℂ) * ((t : ℂ) ^ (s - 1) • f t) - (t : ℂ) ^ (s - 1) • g t) from by
    funext t
    simp only [smul_eq_mul]
    ring]
  rw [MeasureTheory.integral_sub (hf.const_mul 2) hg, MeasureTheory.integral_const_mul]

/-- **Mellin transform of `H0C = 2 C0C - J0C`.** -/
theorem mellin_H0C {φ : ℝ → ℂ} {s : ℂ}
    (hf : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • C0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • J0C φ t)
      (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Htilde0 φ s = 2 * mellin (C0C φ) s - mellin (J0C φ) s := by
  unfold Htilde0 H0C
  exact mellin_two_sub hf hg

end BandCollapse
