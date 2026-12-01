import H0Weight

namespace BandCollapse

open MeasureTheory
open Filter
open scoped Topology

/-!
# Inputs for (7.12): the integer values (7.11) and the constants `c_φ`, `a₀`

Li–Liu's Lemma 7.2 uses the integer values of `H0` at positive integers, (7.11):
`C0(k) = 0` for `k ≥ 1`, `J0(k) = 0` for `k ≥ 2`, and `H0(1) = -c_φ`, where
`c_φ = ∫_0^1 φ(u)^2 du`.  The real-valued versions are in `Beta5.lean`; the complex-valued
statements needed by the Mellin/contour arguments of (7.8)–(7.12) are collected here.

The symmetry `φ(u) = φ(1-u)` is the paper's assumption on the weight; it enters only in the
value `J0(1) = c_φ`. -/

/-- The complex analogue of the paper's constant `c_φ = ∫_0^1 φ(u)² du`. -/
noncomputable def cphiC (φ : ℝ → ℂ) : ℂ := ∫ u in Set.Ioc (0 : ℝ) 1, (φ u) ^ 2

/-- The complex analogue of `a₀ = ∫_0^∞ φ`. -/
noncomputable def a0C (φ : ℝ → ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), φ u

/-- (7.11): `C0(k) = 0` for every real `k ≥ 1`. -/
theorem C0C_eq_zero_of_one_le {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {k : ℝ} (hk : 1 ≤ k) :
    C0C φ k = 0 :=
  C0C_eq_zero_of_one_third_lt hsupp (by linarith)

/-- (7.11): `J0(k) = 0` for every real `k ≥ 2`. -/
theorem J0C_eq_zero_of_two_le {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {k : ℝ} (hk : 2 ≤ k) :
    J0C φ k = 0 :=
  J0C_eq_zero_of_four_thirds_lt hsupp (by linarith)

/-- (7.4)/(7.11): under the symmetry `φ(u) = φ(1-u)`, `J0(1) = c_φ`. -/
theorem J0C_one_eq_cphiC {φ : ℝ → ℂ} (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) :
    J0C φ 1 = cphiC φ := by
  unfold J0C cphiC
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
  rw [hφsym u]
  ring

/-- (7.11): `H0(1) = -c_φ`. -/
theorem H0C_one_eq_neg_cphiC {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) :
    H0C φ 1 = -cphiC φ := by
  unfold H0C
  rw [C0C_eq_zero_of_one_third_lt hsupp (by norm_num : (1 / 3 : ℝ) < 1), J0C_one_eq_cphiC hφsym]
  ring

/-- (7.11), packaged: for every positive integer `k`, `H0(k) = -c_φ` when `k = 1` and
`H0(k) = 0` otherwise. -/
theorem H0C_natCast_eq {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) (k : ℕ) (hk : 1 ≤ k) :
    H0C φ (k : ℝ) = if k = 1 then -cphiC φ else 0 := by
  by_cases h1 : k = 1
  · subst h1
    simp [H0C_one_eq_neg_cphiC hsupp hφsym]
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ k)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [ite_eq_right h1]
    unfold H0C
    rw [C0C_eq_zero_of_one_third_lt hsupp (by linarith),
      J0C_eq_zero_of_four_thirds_lt hsupp (by linarith)]
    ring

open MeasureTheory in
/-- Complex `a₀` equals the whole-line integral by support. -/
theorem integral_phiC_eq_a0C {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    ∫ u : ℝ, φ u = a0C φ := by
  unfold a0C
  have hzero : ∀ u : ℝ, u ∉ Set.Ioi (0 : ℝ) → φ u = 0 := by
    intro u hu
    simp only [Set.mem_Ioi, not_lt] at hu
    by_contra h
    have := hsupp u h
    linarith [this.1]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

open MeasureTheory in
/-- `C0` is even (complex version). -/
theorem C0C_neg {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    C0C φ (-y) = C0C φ y := by
  rw [C0C_eq_integral hsupp, C0C_eq_integral hsupp]
  have h1 : (∫ u : ℝ, φ u * φ (u + (-y))) = ∫ u : ℝ, φ u * φ (u - y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    show φ u * φ (u + -y) = φ u * φ (u - y)
    rw [← sub_eq_add_neg]
  rw [h1]
  calc ∫ u : ℝ, φ u * φ (u - y)
      = ∫ u : ℝ, φ (y + u) * φ u := by
          rw [← integral_add_left_eq_self (μ := volume) (fun u : ℝ => φ u * φ (u - y)) y]
          simp only [add_sub_cancel_left]
    _ = ∫ u : ℝ, φ u * φ (u + y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
          show φ (y + u) * φ u = φ u * φ (u + y)
          rw [add_comm y u, mul_comm]

open MeasureTheory in
/-- **(7.10), first identity**, complex version: `∫_ℝ C0 = a0²`. -/
theorem integral_C0C {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y)))) :
    ∫ y : ℝ, C0C φ y = (a0C φ) ^ 2 := by
  simp_rw [C0C_eq_integral hsupp]
  rw [integral_integral_swap hint]
  have hinner : ∀ u : ℝ, ∫ y : ℝ, φ u * φ (u + y) = φ u * a0C φ := by
    intro u
    rw [integral_const_mul, integral_add_left_eq_self (μ := volume) φ u, integral_phiC_eq_a0C hsupp]
  simp_rw [hinner]
  rw [integral_mul_const, integral_phiC_eq_a0C hsupp]
  ring

open MeasureTheory in
/-- **(7.10), second identity**, complex version: `∫_ℝ J0 = a0²`. -/
theorem integral_J0C {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u)))) :
    ∫ y : ℝ, J0C φ y = (a0C φ) ^ 2 := by
  simp_rw [J0C_eq_integral hsupp]
  rw [integral_integral_swap hint]
  have hsub : ∀ u : ℝ, (∫ y : ℝ, φ (y - u)) = ∫ v : ℝ, φ v := by
    intro u
    have h := integral_add_left_eq_self (μ := volume) φ (-u)
    simpa [sub_eq_add_neg, add_comm] using h
  have hinner : ∀ u : ℝ, ∫ y : ℝ, φ u * φ (y - u) = φ u * a0C φ := by
    intro u
    rw [integral_const_mul, hsub u, integral_phiC_eq_a0C hsupp]
  simp_rw [hinner]
  rw [integral_mul_const, integral_phiC_eq_a0C hsupp]
  ring

open MeasureTheory in
/-- **(7.10), first identity on the half line**, complex version: `∫_0^∞ C0 = a0²/2`. -/
theorem integral_Ioi_C0C {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y))))
    (hfC : Integrable (C0C φ)) :
    ∫ y in Set.Ioi (0 : ℝ), C0C φ y = (a0C φ) ^ 2 / 2 := by
  have hfull : ∫ y : ℝ, C0C φ y = (a0C φ) ^ 2 := integral_C0C hsupp hint
  have hIic : ∫ y in Set.Iic (0 : ℝ), C0C φ y = ∫ y in Set.Ioi (0 : ℝ), C0C φ y := by
    calc ∫ y in Set.Iic (0 : ℝ), C0C φ y
        = ∫ y in Set.Iic (0 : ℝ), C0C φ (-y) :=
          setIntegral_congr_fun measurableSet_Iic (fun y _ => (C0C_neg hsupp y).symm)
      _ = ∫ y in Set.Ioi (-(0 : ℝ)), C0C φ y := integral_comp_neg_Iic (0 : ℝ) (C0C φ)
      _ = ∫ y in Set.Ioi (0 : ℝ), C0C φ y := by rw [neg_zero]
  have hsplit : (∫ y in Set.Iic (0 : ℝ), C0C φ y) + (∫ y in Set.Ioi (0 : ℝ), C0C φ y)
      = ∫ y : ℝ, C0C φ y := by
    have h := integral_add_compl (μ := volume) (f := C0C φ) (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi hfC
    rw [Set.compl_Ioi, add_comm] at h
    exact h
  have h2 : (2 : ℂ) * (∫ y in Set.Ioi (0 : ℝ), C0C φ y) = (a0C φ) ^ 2 := by
    calc (2 : ℂ) * (∫ y in Set.Ioi (0 : ℝ), C0C φ y)
        = (∫ y in Set.Iic (0 : ℝ), C0C φ y) + (∫ y in Set.Ioi (0 : ℝ), C0C φ y) := by
          rw [two_mul, ← hIic]
      _ = ∫ y : ℝ, C0C φ y := hsplit
      _ = (a0C φ) ^ 2 := hfull
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]
  exact h2

open MeasureTheory in
/-- **(7.10), second identity on the half line**, complex version: `∫_0^∞ J0 = a0²`
(the support of `J0` lies in `(0, ∞)`). -/
theorem integral_Ioi_J0C {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hint : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u)))) :
    ∫ y in Set.Ioi (0 : ℝ), J0C φ y = (a0C φ) ^ 2 := by
  have hzero : ∀ y : ℝ, y ∉ Set.Ioi (0 : ℝ) → J0C φ y = 0 := by
    intro y hy
    simp only [Set.mem_Ioi, not_lt] at hy
    exact J0C_eq_zero_of_le_two_thirds hsupp (by linarith)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact integral_J0C hsupp hint

open MeasureTheory in
/-- **(7.10), third identity**, complex version: `∫_0^∞ H0 = 0`.  In Mellin language this
is `Htilde0(1) = 0`, the input for removability of the pole at `w = 1`. -/
theorem integral_Ioi_H0C {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hintC : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y))))
    (hintJ : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u))))
    (hC : Integrable (C0C φ)) (hJ : Integrable (J0C φ)) :
    ∫ y in Set.Ioi (0 : ℝ), H0C φ y = 0 := by
  unfold H0C
  rw [integral_sub (hC.integrableOn.const_mul 2) hJ.integrableOn, integral_const_mul,
    integral_Ioi_C0C hsupp hintC hC, integral_Ioi_J0C hsupp hintJ]
  ring

open MeasureTheory in
/-- **(7.10) in Mellin form:** `Htilde0(1) = 0`. -/
theorem Htilde0_one_eq_zero {φ : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hintC : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (u + y))))
    (hintJ : Integrable (Function.uncurry (fun (y u : ℝ) => φ u * φ (y - u))))
    (hC : Integrable (C0C φ)) (hJ : Integrable (J0C φ)) :
    Htilde0 φ 1 = 0 := by
  unfold Htilde0 mellin
  have hpt : ∀ y : ℝ, ((y : ℂ) ^ ((1 : ℂ) - 1)) • H0C φ y = H0C φ y := by
    intro y
    rw [sub_self, Complex.cpow_zero, one_smul]
  simp_rw [hpt]
  exact integral_Ioi_H0C hsupp hintC hintJ hC hJ

open MeasureTheory in
/-- **Holomorphy of the Mellin transform of a compactly supported function that is bounded
near `0`.**  For `Re w > 0`, the Mellin transform `∫_0^∞ f(y) y^(w-1) dy` is differentiable,
provided `f` is locally integrable on `(0, ∞)`, bounded near `0`, and vanishes beyond `4/3`.

This is Mathlib's `mellin_differentiableAt_of_isBigO_rpow` with the growth conditions at
`0` and `∞` reduced to boundedness (near `0`) and compact support. -/
theorem mellin_differentiableAt_of_support {f : ℝ → ℂ} {C : ℝ} {w : ℂ}
    (hfc : LocallyIntegrableOn f (Set.Ioi (0 : ℝ)))
    (hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖f y‖ ≤ C)
    (hsupp : ∀ y : ℝ, 4 / 3 < y → f y = 0) (hw : 0 < w.re) :
    DifferentiableAt ℂ (mellin f) w := by
  refine mellin_differentiableAt_of_isBigO_rpow (a := w.re + 1) (b := 0) hfc ?_ ?_ ?_ hw
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (4 / 3 : ℝ)] with y hy
    rw [hsupp y hy, norm_zero, one_mul]
    exact norm_nonneg _
  · linarith
  · refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [hbound] with y hy
    rw [show (-(0 : ℝ)) = 0 by norm_num, Real.rpow_zero, norm_one, mul_one]
    exact le_trans hy (le_max_left _ _)

open MeasureTheory in
/-- **(7.12), step (b):** `Htilde0 φ` is holomorphic on `Re w > 0` for a weight `φ` supported
in the open window, with `H0C φ` locally integrable on `(0, ∞)` and bounded near `0`. -/
theorem Htilde0_differentiableAt {φ : ℝ → ℂ} {C : ℝ}
    (hfc : LocallyIntegrableOn (H0C φ) (Set.Ioi (0 : ℝ)))
    (hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖H0C φ y‖ ≤ C)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (Htilde0 φ) w := by
  have hsupp : ∀ y : ℝ, 4 / 3 < y → H0C φ y = 0 := fun y hy => H0C_eq_zero_of_gt hφ hy
  exact mellin_differentiableAt_of_support hfc hbound hsupp hw

open MeasureTheory in
/-- **(7.12), step (c) input:** `Htilde0 φ` is holomorphic at `w = 1` (where the pole of
`S_N` sits). -/
theorem Htilde0_differentiableAt_one {φ : ℝ → ℂ} {C : ℝ}
    (hfc : LocallyIntegrableOn (H0C φ) (Set.Ioi (0 : ℝ)))
    (hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖H0C φ y‖ ≤ C)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    DifferentiableAt ℂ (Htilde0 φ) 1 := by
  refine Htilde0_differentiableAt hfc hbound hφ ?_
  norm_num

open MeasureTheory in
/-- Bounds for `C0` at the level of the sup norm: `‖C0 y‖ ≤ B ∫ ‖φ‖`. -/
theorem norm_C0C_le {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hInt : Integrable (fun u : ℝ => ‖φ u‖)) (y : ℝ) :
    ‖C0C φ y‖ ≤ B * ∫ u : ℝ, ‖φ u‖ := by
  have h1 : ‖C0C φ y‖ ≤ ∫ u in Set.Ioi (0 : ℝ), ‖φ u * φ (u + y)‖ := by
    unfold C0C
    exact norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi (0 : ℝ))) (f := fun u : ℝ => φ u * φ (u + y))
  have hshift : Continuous fun u : ℝ => φ (u + y) := hφc.comp (continuous_id.add continuous_const)
  have hIntC : Integrable (fun u : ℝ => ‖φ (u + y)‖) := by
    have := hInt.comp_add_right y
    simpa [Function.comp, add_comm] using this
  have hmeas1 : AEStronglyMeasurable (fun u : ℝ => ‖φ u * φ (u + y)‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((hφc.measurable.mul hshift.measurable).norm).aestronglyMeasurable
  have hInt1 : Integrable (fun u : ℝ => ‖φ u * φ (u + y)‖) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Integrable.mono' ((hIntC.const_mul B).integrableOn) hmeas1 ?_
    filter_upwards with u
    have hb : ‖φ u * φ (u + y)‖ ≤ B * ‖φ (u + y)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB u) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hb
  have h2 : ∫ u in Set.Ioi (0 : ℝ), ‖φ u * φ (u + y)‖
      ≤ B * ∫ u in Set.Ioi (0 : ℝ), ‖φ (u + y)‖ := by
    have hmono : ∫ u in Set.Ioi (0 : ℝ), ‖φ u * φ (u + y)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), B * ‖φ (u + y)‖ := by
      refine integral_mono_ae hInt1 ((hIntC.const_mul B).integrableOn) ?_
      filter_upwards with u
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB u) (norm_nonneg _)
    rw [integral_const_mul] at hmono
    exact hmono
  have h3 : ∫ u in Set.Ioi (0 : ℝ), ‖φ (u + y)‖ ≤ ∫ u : ℝ, ‖φ u‖ := by
    have hle : ∫ u in Set.Ioi (0 : ℝ), ‖φ (u + y)‖ ≤ ∫ u : ℝ, ‖φ (u + y)‖ :=
      setIntegral_le_integral hIntC (Filter.Eventually.of_forall (fun u => norm_nonneg _))
    have heq : (∫ u : ℝ, ‖φ (u + y)‖) = ∫ u : ℝ, ‖φ u‖ := by
      simpa [add_comm] using integral_add_left_eq_self (μ := volume) (fun u : ℝ => ‖φ u‖) y
    linarith
  calc ‖C0C φ y‖ ≤ ∫ u in Set.Ioi (0 : ℝ), ‖φ u * φ (u + y)‖ := h1
    _ ≤ B * ∫ u in Set.Ioi (0 : ℝ), ‖φ (u + y)‖ := h2
    _ ≤ B * ∫ u : ℝ, ‖φ u‖ := mul_le_mul_of_nonneg_left h3 hBnn

open MeasureTheory in
/-- Bound for `J0`: `‖J0 y‖ ≤ B² (4/3)`, from the pointwise bound and support. -/
theorem norm_J0C_le {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (y : ℝ) :
    ‖J0C φ y‖ ≤ B ^ 2 * (4 / 3) := by
  by_cases hy : y ≤ 4 / 3
  · have h1 : ‖J0C φ y‖ ≤ ∫ u in Set.Ioc (0 : ℝ) y, ‖φ u * φ (y - u)‖ := by
      unfold J0C
      exact norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc (0 : ℝ) y)) (f := fun u : ℝ => φ u * φ (y - u))
    have hshift : Continuous fun u : ℝ => φ (y - u) := hφc.comp (continuous_const.sub continuous_id)
    have hmeas1 : AEStronglyMeasurable (fun u : ℝ => ‖φ u * φ (y - u)‖)
        (volume.restrict (Set.Ioc (0 : ℝ) y)) :=
      ((hφc.measurable.mul hshift.measurable).norm).aestronglyMeasurable
    have hIntc : Integrable (fun u : ℝ => (B ^ 2 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) y)) :=
      integrableOn_const (μ := volume) (s := Set.Ioc (0 : ℝ) y)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have h2 : ∫ u in Set.Ioc (0 : ℝ) y, ‖φ u * φ (y - u)‖ ≤ ∫ u in Set.Ioc (0 : ℝ) y, B ^ 2 := by
      refine integral_mono_ae ?_ hIntc ?_
      · refine Integrable.mono' hIntc hmeas1 ?_
        filter_upwards with u
        have hb : ‖φ u * φ (y - u)‖ ≤ B * B := by
          rw [norm_mul]
          exact mul_le_mul (hB u) (hB (y - u)) (norm_nonneg _) hBnn
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_two]
        exact hb
      · filter_upwards with u
        have hb : ‖φ u * φ (y - u)‖ ≤ B * B := by
          rw [norm_mul]
          exact mul_le_mul (hB u) (hB (y - u)) (norm_nonneg _) hBnn
        rw [pow_two]
        exact hb
    have h3 : ∫ u in Set.Ioc (0 : ℝ) y, (B ^ 2 : ℝ) = B ^ 2 * (volume.real (Set.Ioc (0 : ℝ) y)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    have h4 : volume.real (Set.Ioc (0 : ℝ) y) ≤ 4 / 3 := by
      have hsub : Set.Ioc (0 : ℝ) y ⊆ Set.Ioc (0 : ℝ) (4 / 3) := fun x hx =>
        ⟨hx.1, le_trans hx.2 hy⟩
      calc volume.real (Set.Ioc (0 : ℝ) y) ≤ volume.real (Set.Ioc (0 : ℝ) (4 / 3)) :=
            MeasureTheory.measureReal_mono hsub
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        _ = 4 / 3 := by
            rw [MeasureTheory.measureReal_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3 - 0)]
            norm_num
    calc ‖J0C φ y‖ ≤ ∫ u in Set.Ioc (0 : ℝ) y, ‖φ u * φ (y - u)‖ := h1
      _ ≤ ∫ u in Set.Ioc (0 : ℝ) y, B ^ 2 := h2
      _ = B ^ 2 * volume.real (Set.Ioc (0 : ℝ) y) := h3
      _ ≤ B ^ 2 * (4 / 3) := mul_le_mul_of_nonneg_left h4 (sq_nonneg B)
  · push Not at hy
    rw [J0C_eq_zero_of_four_thirds_lt hφ hy, norm_zero]
    exact mul_nonneg (sq_nonneg B) (by norm_num)

open MeasureTheory in
/-- Uniform bound for `H0 = 2 C0 - J0`. -/
theorem norm_H0C_le {φ : ℝ → ℂ} {B : ℝ} (hφc : Continuous φ)
    (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hInt : Integrable (fun u : ℝ => ‖φ u‖)) (y : ℝ) :
    ‖H0C φ y‖ ≤ 2 * (B * ∫ u : ℝ, ‖φ u‖) + B ^ 2 * (4 / 3) := by
  have hC := norm_C0C_le hφc hB hBnn hInt y
  have hJ := norm_J0C_le hφc hB hBnn hφ y
  unfold H0C
  calc ‖2 * C0C φ y - J0C φ y‖ ≤ ‖2 * C0C φ y‖ + ‖J0C φ y‖ := norm_sub_le _ _
    _ = 2 * ‖C0C φ y‖ + ‖J0C φ y‖ := by rw [norm_mul]; norm_num
    _ ≤ 2 * (B * ∫ u : ℝ, ‖φ u‖) + B ^ 2 * (4 / 3) := by linarith

open MeasureTheory in
/-- **Holomorphy with integration-theoretic inputs bundled as `Integrable (H0C φ)` and a
pointwise bound.** -/
theorem Htilde0_differentiableAt_of_integrable {φ : ℝ → ℂ} {C : ℝ}
    (hInt : Integrable (H0C φ)) (hB : ∀ y : ℝ, ‖H0C φ y‖ ≤ C)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (Htilde0 φ) w := by
  have hfc : LocallyIntegrableOn (H0C φ) (Set.Ioi (0 : ℝ)) :=
    hInt.locallyIntegrable.locallyIntegrableOn _
  exact Htilde0_differentiableAt hfc (Filter.Eventually.of_forall hB) hφ hw

open MeasureTheory in
/-- **Holomorphy for a continuous compactly supported weight**, with the integrability of
`H0C` and the sup bound supplied by the preceding estimates. -/
theorem Htilde0_differentiableAt_of_continuous {φ : ℝ → ℂ} {B : ℝ}
    (hφc : Continuous φ) (hB : ∀ u : ℝ, ‖φ u‖ ≤ B) (hBnn : 0 ≤ B)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hIntφ : Integrable (fun u : ℝ => ‖φ u‖)) (hIntH0 : Integrable (H0C φ))
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (Htilde0 φ) w :=
  Htilde0_differentiableAt_of_integrable hIntH0
    (norm_H0C_le hφc hB hBnn hφ hIntφ) hφ hw

open MeasureTheory in
/-- **Holomorphy for any `C^6` model weight** (`PhiSix`): the continuity and the sup bound
are extracted from the model, so only the two integrability inputs remain. -/
theorem Htilde0_differentiableAt_of_PhiSix {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆)
    (hIntφ : Integrable (fun u : ℝ => ‖φ u‖)) (hIntH0 : Integrable (H0C φ))
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (Htilde0 φ) w := by
  obtain ⟨B, hB⟩ := exists_bound_of_continuous_of_support_subset (f := φ)
    (hPS.hcont 0 (by norm_num)) (hPS.hsupp 0 (by norm_num))
  exact Htilde0_differentiableAt_of_continuous (hPS.hcont 0 (by norm_num))
    (fun u => le_trans (hB u) (le_max_left _ _)) (le_max_right _ _)
    (hPS.hsupp 0 (by norm_num)) hIntφ hIntH0 hw

open MeasureTheory in
/-- **`Htilde0` is holomorphic at `w = 1` for a `C^6` model weight.** -/
theorem Htilde0_differentiableAt_one_of_PhiSix {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆)
    (hIntφ : Integrable (fun u : ℝ => ‖φ u‖)) (hIntH0 : Integrable (H0C φ)) :
    DifferentiableAt ℂ (Htilde0 φ) 1 := by
  refine Htilde0_differentiableAt_of_PhiSix hPS hIntφ hIntH0 ?_
  norm_num

open MeasureTheory in
/-- `‖φ‖` is integrable for a continuous weight supported in the open window. -/
theorem integrable_norm_of_continuous_support {φ : ℝ → ℂ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Integrable (fun u : ℝ => ‖φ u‖) := by
  refine integrable_of_continuous_of_support_subset (F := fun u : ℝ => ‖φ u‖)
    (K := Set.Icc (1 / 3 : ℝ) (2 / 3)) hφc.norm isCompact_Icc ?_
  intro u hu
  rw [Function.mem_support] at hu
  have hne : φ u ≠ 0 := by
    intro hzero
    exact hu (by rw [hzero, norm_zero])
  exact ⟨(hφ u hne).1.le, (hφ u hne).2.le⟩

open MeasureTheory in
/-- `C0` is integrable for a continuous weight supported in the open window (Fubini applied
to the continuous compactly supported kernel `(y,u) ↦ φ u · φ (u+y)`). -/
theorem integrable_C0C_of_continuous_support {φ : ℝ → ℂ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Integrable (C0C φ) := by
  set F : ℝ × ℝ → ℂ := fun p => φ p.2 * φ (p.2 + p.1) with hFdef
  have hcont : Continuous F := by
    rw [hFdef]
    fun_prop
  have hK : IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
      p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
    have hclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
      have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
        isClosed_Icc.preimage continuous_snd
      have h2 : IsClosed {p : ℝ × ℝ | p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
        isClosed_Icc.preimage (continuous_snd.add continuous_fst)
      simpa only [Set.ofPred_and] using h1.inter h2
    have hsubset : {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} ⊆
        Set.Icc (-1 / 3 : ℝ) (1 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
      rintro p ⟨hp2, hsum⟩
      refine ⟨?_, hp2⟩
      constructor <;> linarith [hp2.1, hp2.2, hsum.1, hsum.2]
    exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsubset
  have hsupp : Function.support F ⊆
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.2 + p.1 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
    intro p hp
    rw [Function.mem_support] at hp
    rw [hFdef] at hp
    change φ p.2 * φ (p.2 + p.1) ≠ 0 at hp
    rw [mul_ne_zero_iff] at hp
    have h2 := hφ p.2 hp.1
    have h1 := hφ (p.2 + p.1) hp.2
    exact ⟨⟨h2.1.le, h2.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
  have hg : Integrable F :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK hsupp)
  have hF : Integrable (fun y : ℝ => ∫ u : ℝ, F (y, u)) := hg.integral_prod_left
  have hF' : Integrable (fun y : ℝ => ∫ u : ℝ, φ u * φ (u + y)) := by
    simpa [hFdef] using hF
  rw [show C0C φ = fun y : ℝ => ∫ u : ℝ, φ u * φ (u + y) from
    funext (C0C_eq_integral hφ)]
  exact hF'

open MeasureTheory in
/-- `J0` is integrable for a continuous weight supported in the open window. -/
theorem integrable_J0C_of_continuous_support {φ : ℝ → ℂ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Integrable (J0C φ) := by
  set F : ℝ × ℝ → ℂ := fun p => φ p.2 * φ (p.1 - p.2) with hFdef
  have hcont : Continuous F := by
    rw [hFdef]
    fun_prop
  have hK : IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
      p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
    have hclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
      have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
        isClosed_Icc.preimage continuous_snd
      have h2 : IsClosed {p : ℝ × ℝ | p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} :=
        isClosed_Icc.preimage (continuous_fst.sub continuous_snd)
      simpa only [Set.ofPred_and] using h1.inter h2
    have hsubset : {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} ⊆
        Set.Icc (2 / 3 : ℝ) (4 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
      rintro p ⟨hp2, hdiff⟩
      refine ⟨?_, hp2⟩
      constructor <;> linarith [hp2.1, hp2.2, hdiff.1, hdiff.2]
    exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsubset
  have hsupp : Function.support F ⊆
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧
        p.1 - p.2 ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)} := by
    intro p hp
    rw [Function.mem_support] at hp
    rw [hFdef] at hp
    change φ p.2 * φ (p.1 - p.2) ≠ 0 at hp
    rw [mul_ne_zero_iff] at hp
    have h2 := hφ p.2 hp.1
    have h1 := hφ (p.1 - p.2) hp.2
    exact ⟨⟨h2.1.le, h2.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
  have hg : Integrable F :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK hsupp)
  have hF : Integrable (fun y : ℝ => ∫ u : ℝ, F (y, u)) := hg.integral_prod_left
  have hF' : Integrable (fun y : ℝ => ∫ u : ℝ, φ u * φ (y - u)) := by
    simpa [hFdef] using hF
  rw [show J0C φ = fun y : ℝ => ∫ u : ℝ, φ u * φ (y - u) from
    funext (J0C_eq_integral hφ)]
  exact hF'

open MeasureTheory in
/-- `H0 = 2 C0 - J0` is integrable for a continuous weight supported in the open window. -/
theorem integrable_H0C_of_continuous_support {φ : ℝ → ℂ} (hφc : Continuous φ)
    (hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Integrable (H0C φ) := by
  have hC := integrable_C0C_of_continuous_support hφc hφ
  have hJ := integrable_J0C_of_continuous_support hφc hφ
  unfold H0C
  exact (hC.const_mul 2).sub hJ

open MeasureTheory in
/-- **(7.12), step (b), unconditional form:** for any `C^6` model weight (`PhiSix`),
`Htilde0 φ` is holomorphic on `Re w > 0` — no integrability hypotheses remain. -/
theorem Htilde0_differentiableAt_PhiSix {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆)
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (Htilde0 φ) w := by
  have hφc : Continuous φ := hPS.hcont 0 (by norm_num)
  have hφ : ∀ u : ℝ, φ u ≠ 0 → u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    hPS.hsupp 0 (by norm_num)
  exact Htilde0_differentiableAt_of_PhiSix hPS
    (integrable_norm_of_continuous_support hφc hφ)
    (integrable_H0C_of_continuous_support hφc hφ) hw

open MeasureTheory in
/-- **(7.12), step (c) input, unconditional form:** `Htilde0` is holomorphic at `w = 1` for
any `C^6` model weight. -/
theorem Htilde0_differentiableAt_one_PhiSix {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆) :
    DifferentiableAt ℂ (Htilde0 φ) 1 := by
  refine Htilde0_differentiableAt_PhiSix hPS ?_
  norm_num

open MeasureTheory in
/-- **(7.12), step (b), Φ-level:** for smooth `Φ` supported with a margin inside the window,
`Htilde0 (u^{-1/2} Φ)` is holomorphic on `Re w > 0`. -/
theorem Htilde0_differentiableAt_of_Phi (Φ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (Htilde0 (H0Weight Φ)) w := by
  obtain ⟨M₆, hPS⟩ := PhiSix_H0Weight hr hr2 hΦ hsupp
  exact Htilde0_differentiableAt_PhiSix hPS hw

end BandCollapse
