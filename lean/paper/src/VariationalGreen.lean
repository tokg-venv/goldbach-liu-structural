import Variational
import HardyStrip

/-! # The constrained variational maximum and the two-line Dirichlet weight -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

/-- The exact Green-form maximum for a real linear objective with one
homogeneous orthogonality constraint. Dividing by zero at a zero constraint
gives zero correction, as required by the unconstrained case. -/
theorem isGreatest_orthogonal_functional_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    IsGreatest {q : ℝ | ∃ x : E, inner ℝ b x = 0 ∧ ‖x‖ ≤ 1 ∧ q = (inner ℝ a x)^2}
      (‖a‖^2-(inner ℝ a b)^2/‖b‖^2) := by
  let c := inner ℝ a b / ‖b‖^2
  let w := a - c • b
  have hwb : inner ℝ b w = 0 := by
    by_cases h : b = 0
    · simp [h]
    · rw [show inner ℝ b w = inner ℝ b a - c*(inner ℝ b b) by simp only [w,inner_sub_right,real_inner_smul_right],
        real_inner_comm a b,real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).symm
  have line (x : E) (hx : inner ℝ b x = 0) : inner ℝ a x = inner ℝ w x := by
    simp [w,inner_sub_left,real_inner_smul_left,hx]
  have hsq : ‖w‖^2 = ‖a‖^2 - (inner ℝ a b)^2/‖b‖^2 := by
    calc ‖w‖^2 = inner ℝ w w := (real_inner_self_eq_norm_sq _).symm
         _ = inner ℝ a w := (line _ hwb).symm
         _ = _ := by rw [show inner ℝ a w = inner ℝ a a - c*(inner ℝ a b) by simp only [w,inner_sub_right,real_inner_smul_right],
                          real_inner_self_eq_norm_sq]; dsimp [c]; ring
  rw [← hsq]
  constructor
  · by_cases hz : w = 0
    · refine ⟨0,by simp,by simp,by simp [hz]⟩
    let x := ‖w‖⁻¹ • w
    have hw := norm_pos_iff.mpr hz
    have hx : inner ℝ b x = 0 := by simp [x,real_inner_smul_right,hwb]
    refine ⟨x,hx,le_of_eq ?_,?_⟩
    · simp [x,norm_smul,inv_mul_cancel₀ hw.ne']
    · rw [line x hx]
      simp [x,real_inner_smul_right, sq, ← mul_assoc,inv_mul_cancel₀ hw.ne']
  · rintro q ⟨x,hx,hn,rfl⟩
    rw [line x hx]
    have hle := (abs_real_inner_le_norm w x).trans (mul_le_of_le_one_right (norm_nonneg w) hn)
    exact (sq_le_sq).2 (by simpa only [abs_of_nonneg (norm_nonneg w)] using hle)

/-- In the coordinate x = Nu, the reciprocal two-line Hardy weight has
exponent β−α in its denominator. -/
theorem inv_hardyWeight_neg_log {x : ℝ} (hx : 0 < x) (α β : ℝ) :
    (hardyWeight α β (-Real.log x))⁻¹ = x^(2*α)/(1+x^(-2*(β-α))) := by
  have exp' (s : ℝ) : Real.exp (2*s*(-Real.log x)) = x^(-(2*s)) := by
    rw [Real.rpow_def_of_pos hx]; congr 1; ring
  rw [hardyWeight,exp',exp',Real.rpow_neg hx.le,Real.rpow_neg hx.le]
  have ed : x^(-2*(β-α)) = x^(2*α)/x^(2*β) := by
    rw [← Real.rpow_sub hx]; congr 1; ring
  rw [ed]
  have ha := Real.rpow_pos_of_pos hx (2*α)
  have hb := Real.rpow_pos_of_pos hx (2*β)
  field_simp

/-- At x > 1 and α > 0 the denominator printed in Section 5 gives a
strictly larger energy weight than the two-line Hardy norm. -/
theorem hardyWeight_lt_printed_energy {x α : ℝ} (hx : 1 < x) (hα : 0 < α) (β : ℝ) :
    (hardyWeight α β (-Real.log x))⁻¹ < x^(2*α)/(1+x^(-2*β)) := by
  have hx0 := zero_lt_one.trans hx
  rw [inv_hardyWeight_neg_log hx0]
  apply div_lt_div_of_pos_left (Real.rpow_pos_of_pos hx0 _) (by positivity)
  exact add_lt_add_right (Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)) _

open MeasureTheory
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private def intervalTest (s : Set ℝ) (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) 1

private theorem intervalTest_inner (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    inner ℝ (intervalTest μ s hs) (intervalTest μ t ht) = μ.real (s ∩ t) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hs ht

/-- Derivative coordinates for the Dirichlet energy: a vector represents
a primitive vanishing at both endpoints when its total integral is zero.
For a positive weight W on (a,b), take dμ = du/W on that interval. -/
def dirichletEnergySpace : Submodule ℝ (Lp ℝ 2 μ) :=
  (innerSL ℝ (intervalTest μ Set.univ MeasurableSet.univ)).ker

/-- Riesz representer of evaluation at x in the derivative coordinates. -/
def greenEvaluation (x : ℝ) : dirichletEnergySpace μ := by
  let e := intervalTest μ Set.univ MeasurableSet.univ
  let h := intervalTest μ (Set.Iic x) measurableSet_Iic
  refine ⟨h - (μ.real (Set.Iic x)/μ.real Set.univ) • e,?_⟩
  change inner ℝ e (h-_ • e) = 0
  simp only [inner_sub_right,real_inner_smul_right,e,h,intervalTest_inner,Set.univ_inter]
  by_cases hz : μ.real Set.univ = 0
  · have hzero := le_antisymm ((measureReal_mono (μ := μ) (Set.subset_univ (Set.Iic x))).trans_eq hz) measureReal_nonneg
    rw [hzero]; simp
  · rw [div_mul_cancel₀ _ hz,sub_self]

/-- The representer evaluates the primitive of a derivative-coordinate vector. -/
theorem greenEvaluation_inner (x : ℝ) (v : dirichletEnergySpace μ) :
    inner ℝ (greenEvaluation μ x) v = ∫ u in Set.Iic x, (v : Lp ℝ 2 μ) u ∂μ := by
  have hv : inner ℝ (intervalTest μ Set.univ MeasurableSet.univ) (v : Lp ℝ 2 μ) = 0 := v.2
  change inner ℝ ((intervalTest μ (Set.Iic x) measurableSet_Iic) - _ • _) (v : Lp ℝ 2 μ) = _
  rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
  exact L2.inner_indicatorConstLp_one measurableSet_Iic _ _

/-- Integral-coordinate Green kernel. If H(x)=μ((-∞,x]) and D=μ(ℝ),
this is H(min x y)−H(x)H(y)/D, with the endpoint correction included. -/
theorem greenEvaluation_gram (x y : ℝ) :
    inner ℝ (greenEvaluation μ x) (greenEvaluation μ y) =
      μ.real (Set.Iic (min x y)) - μ.real (Set.Iic x)*μ.real (Set.Iic y)/μ.real Set.univ := by
  change inner ℝ (intervalTest μ _ _ - _ • intervalTest μ _ _) (intervalTest μ _ _ - _ • intervalTest μ _ _) = _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    intervalTest_inner,Set.inter_univ,Set.univ_inter,Set.Iic_inter_Iic]
  by_cases hz : μ.real Set.univ = 0
  · simp [hz]
  · field_simp
    ring

/-- The squared supremum over the Dirichlet energy unit ball with one
homogeneous moment constraint, for arbitrary Riesz right-hand sides. -/
theorem dirichlet_green_supremum (a b : dirichletEnergySpace μ) :
    sSup {q : ℝ | ∃ v : dirichletEnergySpace μ, inner ℝ b v = 0 ∧ ‖v‖ ≤ 1 ∧ q = (inner ℝ a v)^2}
      = inner ℝ a a - (inner ℝ a b)^2 / inner ℝ b b := by
  simpa only [real_inner_self_eq_norm_sq] using (isGreatest_orthogonal_functional_sq a b).csSup_eq

end BandCollapse
