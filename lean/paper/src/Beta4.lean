import Mobius3
import Mathlib

/-!
# Li--Liu (4.2), first Beta identity: the substitution step

Combining the Moebius change of variables with the pointwise algebra gives

  int_{x>0} x^(-1/2-s) (x+h)^(-1/2-z) dx
    = h^(-(s+z)) int_{0<t<1} t^(-1/2-s) (1-t)^(s+z-1) dt,

and the remaining integral is the Beta integral `B(1/2-s, s+z)` by
definition.  This is exactly Li--Liu's derivation of the first line of (4.2).
-/

open MeasureTheory

namespace BandCollapse

/-- **The substitution step of (4.2) identity 1.** -/
theorem beta_substitution_first {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0:ℝ),
        (x : ℂ) ^ (-(1 / 2) - s) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - z))
      = (h : ℂ) ^ (-(s + z)) *
        ∫ t in Set.Ioo (0:ℝ) 1,
          (t : ℂ) ^ (-(1 / 2) - s) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1) := by
  set g : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (-(1 / 2) - s) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - z) with hg
  rw [integral_Ioi_eq_mobius hh g]
  have hcongr : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ((h / (1 - t) ^ 2 : ℝ) : ℂ) * g (h * t / (1 - t))
        = (h : ℂ) ^ (-(s + z)) *
          ((t : ℂ) ^ (-(1 / 2) - s) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1)) := by
    intro t ht
    simp only [hg]
    exact mobius_integrand_eq hh ht
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  rw [MeasureTheory.integral_const_mul]


/-- **The substitution step of (4.2) identity 2**, the mirror of the first by
interchanging `s` and `z`. -/
theorem beta_substitution_second {s z : ℂ} {h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioi (0:ℝ),
        (x : ℂ) ^ (-(1 / 2) - z) * ((x : ℂ) + (h : ℂ)) ^ (-(1 / 2) - s))
      = (h : ℂ) ^ (-(s + z)) *
        ∫ t in Set.Ioo (0:ℝ) 1,
          (t : ℂ) ^ (-(1 / 2) - z) * ((1 - t : ℝ) : ℂ) ^ (s + z - 1) := by
  have h := beta_substitution_first (s := z) (z := s) hh
  rw [add_comm z s] at h
  exact h

end BandCollapse