import HalfPlane
import H0Seven12Zeta
import Lib.Analytic.PolyaVinogradov.PolyaVinogradov
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.MeasureTheory.Function.Floor

/-! # Dirichlet L-functions on positive half-planes

Abel summation expresses a nonprincipal L-function as the Mellin transform of
its bounded character sums. The identity theorem extends the formula from
absolute convergence to positive real part. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace BandCollapse

private def charPartial {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, χ k

private def charStep {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  if 1 < x then charPartial χ ⌊x⌋₊ else 0

private theorem charPartial_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖charPartial χ n‖ ≤ 2 * Real.sqrt N * (1 + Real.log N) := by
  have hi : Finset.Icc 1 n = Finset.Ioc 0 n := by ext k; simp; omega
  simpa only [charPartial, hi] using polya_vinogradov hχ n

private theorem norm_charStep {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (x : ℝ) :
    ‖charStep χ x‖ ≤ 2 * Real.sqrt N * (1 + Real.log N) := by
  unfold charStep; split_ifs
  · exact charPartial_bound hχ _
  · simpa only [norm_zero] using (norm_nonneg _).trans (charPartial_bound hχ 0)

private theorem measurable_charStep {N : ℕ} (χ : DirichletCharacter ℂ N) : Measurable (charStep χ) :=
  Measurable.ite measurableSet_Ioi ((measurable_of_countable (charPartial χ)).comp Nat.measurable_floor) measurable_const

private theorem differentiableAt_charMellin {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin (charStep χ) (-z)) s := by
  have hm : DifferentiableAt ℂ (mellin (charStep χ)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re-1) ?_ ?_ ?_ ?_ ?_
    · intro x _
      use Set.Ioo (x-1) (x+1), nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)
      exact (integrableOn_const (C := 2 * Real.sqrt N * (1 + Real.log N)) (s := Set.Ioo (x-1) (x+1))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).mono'
        (measurable_charStep χ).aestronglyMeasurable (ae_of_all _ (norm_charStep hχ))
    · exact IsBigO.of_bound (2 * Real.sqrt N * (1 + Real.log N)) (Eventually.of_forall fun x => by simpa using norm_charStep hχ x)
    · simp [hs]
    · apply IsBigO.of_bound 1
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
      simp [charStep,not_lt.mpr hx.2.le]
    · simp
  exact hm.comp s differentiableAt_id.neg

private theorem charMellin_eq_integral {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    mellin (charStep χ) (-s) = ∫ x in Set.Ioi (1:ℝ), charPartial χ ⌊x⌋₊ * (x:ℂ)^(-(s + 1)) := by
  unfold mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi (1:ℝ)) (t := Set.Ioi (0:ℝ))
    (f := fun x : ℝ => (x:ℂ)^(-s-1) • charStep χ x) measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one) (fun x hx => by simp [charStep,show ¬1<x from hx.2])]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp [charStep,show 1<x from hx, smul_eq_mul, mul_comm,show -(s + 1) = -s-1 by ring]

/-- Abel partial summation continued analytically from the absolutely convergent half-plane. -/
private theorem LFunction_eq_charMellin {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : χ.LFunction s = s * mellin (charStep χ) (-s) := by
  let D := {z : ℂ | 0 < z.re}
  have hd : AnalyticOnNhd ℂ (fun z => z*mellin (charStep χ) (-z)) D :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_id.mul (differentiableAt_charMellin hχ hz)).differentiableWithinAt)
      (isOpen_re_gt 0)
  have he {z : ℂ} (hz : 1 < z.re) : χ.LFunction z = z*mellin (charStep χ) (-z) := by
    rw [χ.LFunction_eq_LSeries hz,charMellin_eq_integral]
    apply LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hz)
    refine IsBigO.of_bound (2 * Real.sqrt N * (1 + Real.log N)) (Eventually.of_forall fun n => ?_)
    simpa only [Real.rpow_zero,norm_one,mul_one,charPartial] using charPartial_bound hχ n
  exact ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd (isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq hd
    (isPreconnected_re_gt 0) (show (2 : ℂ) ∈ D by norm_num [D])
    (eventuallyEq_of_mem ((isOpen_re_gt 1).mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re)) (fun z hz => he hz)) hs

/-- Polynomial growth of nonprincipal L on each positive real half-plane. -/
theorem norm_LFunction_le_linear {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * (2 * Real.sqrt N * (1 + Real.log N)/a) := by
  let C := 2 * Real.sqrt N * (1 + Real.log N)
  have hC : 0 ≤ C := (norm_nonneg _).trans (charPartial_bound hχ 0)
  rw [LFunction_eq_charMellin hχ (ha.trans_le hs),norm_mul,charMellin_eq_integral]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let G := fun x : ℝ => charPartial χ ⌊x⌋₊ * (x:ℂ)^(-(s + 1))
  have hdom : IntegrableOn (fun x : ℝ => C * x^(-(a + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(a + 1) < -1) zero_lt_one).const_mul C
  have hp (x : ℝ) (hx : 1<x) : ‖G x‖ ≤ C * x^(-(a + 1)) := by
    dsimp [G]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
    apply mul_le_mul (charPartial_bound hχ _) _ (Real.rpow_nonneg (by linarith) _) hC
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    simp; linarith
  have hm : Measurable G := ((measurable_of_countable (charPartial χ)).comp Nat.measurable_floor).mul (by fun_prop)
  have hI := hdom.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hp x hx)
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x in Set.Ioi (1:ℝ), C*x^(-(a + 1)) := setIntegral_mono_on hI.norm hdom measurableSet_Ioi hp
    _ = _ := by rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -(a + 1) < -1) zero_lt_one]; simp [C]; ring

end BandCollapse
