import Kminus
import IntervalIBP2

namespace BandCollapse

open MeasureTheory

/-- **The Beta integrand, as a named function with an explicit codomain type.**

Naming it is not cosmetic: `intervalIntegral.norm_integral_le_integral_norm` needs the
codomain `E` determined, and with an inline lambda whose body ends in a `cpow` the elaboration
leaves `E` a metavariable, stalling with `typeclass instance problem is stuck: NormedSpace ℝ
?m`.  A named function fixes `E = ℂ` by construction. -/
noncomputable def betaKernel (s t : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (t - 1)

/-- **Absolute-value bound for the Beta integral.**  For `Re s, Re t > 0`,

  ‖Beta s t‖ ≤ ∫_0^1 x^(Re s - 1) (1-x)^(Re t - 1) dx.

On a vertical contour `Re z = eta` the right-hand side is a fixed number, which bounds the
model kernel `K_-` there -- without needing Gamma asymptotics, which Mathlib does not have. -/
theorem norm_Beta_le {s t : ℂ} (_hs : 0 < s.re) (_ht : 0 < t.re) :
    ‖Beta s t‖ ≤ ∫ x in (0 : ℝ)..1, x ^ (s.re - 1) * (1 - x) ^ (t.re - 1) := by
  unfold Beta Complex.betaIntegral
  change ‖∫ x in (0 : ℝ)..1, betaKernel s t x‖ ≤ _
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := betaKernel s t) (a := (0 : ℝ)) (b := 1) (by norm_num)
  refine le_trans h ?_
  rw [show (∫ x in (0 : ℝ)..1, ‖betaKernel s t x‖)
      = ∫ x in (0 : ℝ)..1, x ^ (s.re - 1) * (1 - x) ^ (t.re - 1) from by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ∉ ({0, 1} : Set ℝ) := by
      rw [MeasureTheory.ae_iff]
      have hset : {x : ℝ | ¬x ∉ ({0, 1} : Set ℝ)} = ({0, 1} : Set ℝ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
      rw [hset]
      exact ((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton 1)).measure_zero volume
    filter_upwards [hne] with x hx hxc
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hxc
    have hx0 : (0 : ℝ) < x := hxc.1
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact hx (by simp)
    have hx2 : (0 : ℝ) < 1 - x := by
      rcases lt_or_eq_of_le hxc.2 with h | h
      · linarith
      · exact absurd h hx1
    have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by
      push_cast
      ring
    show ‖betaKernel s t x‖ = x ^ (s.re - 1) * (1 - x) ^ (t.re - 1)
    unfold betaKernel
    rw [hcast, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.norm_cpow_eq_rpow_re_of_pos hx2]
    norm_num]

end BandCollapse
