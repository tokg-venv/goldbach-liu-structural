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
theorem norm_Beta_le {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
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
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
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


open MeasureTheory in
/-- **The model kernel `K_-` is bounded along a vertical contour.**  With `s = η + i t` and
`z = w - η - i t`, the three Beta arguments of `K_-` are

  1/2 - s      (real part 1/2 - η),
  1/2 - z      (real part 1/2 - Re w + η),
  s + z = w    (real part Re w),

all independent of `t`.  So `norm_Beta_le` bounds each of the three by a fixed real number,
and their sum bounds `K_-` uniformly in `t`.  This is the estimate the contour integral in
(7.8) needs, and it avoids Gamma asymptotics entirely. -/
theorem norm_Kminus_bdd {η : ℝ} {w : ℂ} (hη : 0 < 1 / 2 - η) (hw : 0 < w.re)
    (hz : 0 < 1 / 2 - w.re + η) :
    ∃ C : ℝ, ∀ t : ℝ,
      ‖Kminus ((η : ℂ) + (t : ℂ) * Complex.I) (w - (η : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C := by
  refine ⟨(∫ x in (0 : ℝ)..1, x ^ (1 / 2 - η - 1) * (1 - x) ^ (w.re - 1))
        + (∫ x in (0 : ℝ)..1, x ^ (1 / 2 - w.re + η - 1) * (1 - x) ^ (w.re - 1))
        + (∫ x in (0 : ℝ)..1, x ^ (1 / 2 - η - 1) * (1 - x) ^ (1 / 2 - w.re + η - 1)), ?_⟩
  intro t
  set s : ℂ := (η : ℂ) + (t : ℂ) * Complex.I with hs
  set z : ℂ := w - (η : ℂ) - (t : ℂ) * Complex.I with hzdef
  have hsre : s.re = η := by simp [hs]
  have hzre : z.re = w.re - η := by simp [hzdef]
  have hsum : s + z = w := by
    rw [hs, hzdef]
    ring
  have h1 : (0 : ℝ) < (1 / 2 - s).re := by rw [Complex.sub_re, hsre]; simpa using hη
  have h2 : (0 : ℝ) < (1 / 2 - z).re := by
    rw [Complex.sub_re, hzre]
    linarith
  have h3 : (0 : ℝ) < (s + z).re := by rw [hsum]; exact hw
  have b1 := norm_Beta_le (s := 1 / 2 - s) (t := s + z) h1 h3
  have b2 := norm_Beta_le (s := 1 / 2 - z) (t := s + z) h2 h3
  have b3 := norm_Beta_le (s := 1 / 2 - s) (t := 1 / 2 - z) h1 h2
  have e1 : (1 / 2 - s).re = 1 / 2 - η := by rw [Complex.sub_re, hsre]; norm_num
  have e2 : (s + z).re = w.re := by rw [hsum]
  have e3 : (1 / 2 - z).re = 1 / 2 - w.re + η := by rw [Complex.sub_re, hzre]; ring
  rw [e1, e2, e3] at b1 b2 b3
  unfold Kminus
  calc ‖Beta (1 / 2 - s) (s + z) + Beta (1 / 2 - z) (s + z) - Beta (1 / 2 - s) (1 / 2 - z)‖
      ≤ ‖Beta (1 / 2 - s) (s + z) + Beta (1 / 2 - z) (s + z)‖
          + ‖Beta (1 / 2 - s) (1 / 2 - z)‖ := norm_sub_le _ _
    _ ≤ (‖Beta (1 / 2 - s) (s + z)‖ + ‖Beta (1 / 2 - z) (s + z)‖)
          + ‖Beta (1 / 2 - s) (1 / 2 - z)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by linarith [b1, b2, b3]

end BandCollapse
