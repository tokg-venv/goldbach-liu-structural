import MellinPow24

namespace BandCollapse

open MeasureTheory

/-- The joint map `(x, z) ↦ x^z` on `ℂ × ℂ` is measurable. -/
theorem measurable_cpow : Measurable (fun p : ℂ × ℂ => p.1 ^ p.2) := by
  have hlog : Measurable (fun p : ℂ × ℂ => Complex.log p.1) :=
    Complex.measurable_log.comp measurable_fst
  have hmul : Measurable (fun p : ℂ × ℂ => Complex.log p.1 * p.2) :=
    hlog.mul measurable_snd
  have hexp : Measurable (fun p : ℂ × ℂ => Complex.exp (Complex.log p.1 * p.2)) :=
    Complex.measurable_exp.comp hmul
  have hzero : MeasurableSet {p : ℂ × ℂ | p.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hz : Measurable (fun p : ℂ × ℂ => if p.2 = 0 then (1 : ℂ) else 0) := by
    refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
      measurable_const
  have hfun : (fun p : ℂ × ℂ => p.1 ^ p.2)
      = fun p => if p.1 = 0 then (if p.2 = 0 then (1 : ℂ) else 0)
          else Complex.exp (Complex.log p.1 * p.2) := by
    funext p
    rw [Complex.cpow_def]
  rw [hfun]
  exact Measurable.ite hzero hz hexp

/-- **Measurability of the Beta function along a measurable curve**: for measurable `u`, the
map `t ↦ B(u t, w)` is measurable. -/
theorem measurable_beta_vertical {u : ℝ → ℂ} (hu : Measurable u) (w : ℂ) :
    Measurable (fun t : ℝ => Beta (u t) w) := by
  have hxg : Measurable (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_snd
  have hexp : Measurable (fun p : ℝ × ℝ => u p.1 - 1) :=
    (hu.comp measurable_fst).sub measurable_const
  have hexp1 : Measurable (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ) ^ (u p.1 - 1)) := by
    have hfun : (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ) ^ (u p.1 - 1))
        = fun p => if ((p.2 : ℝ) : ℂ) = 0 then (if u p.1 - 1 = 0 then (1 : ℂ) else 0)
            else Complex.exp (Complex.log ((p.2 : ℝ) : ℂ) * (u p.1 - 1)) := by
      funext p
      rw [Complex.cpow_def]
    rw [hfun]
    refine Measurable.ite (hxg (measurableSet_singleton 0)) ?_ ?_
    · exact Measurable.ite (hexp (measurableSet_singleton 0)) measurable_const measurable_const
    · exact Complex.measurable_exp.comp ((Complex.measurable_log.comp hxg).mul hexp)
  have hone_sub : Measurable (fun p : ℝ × ℝ => (1 : ℂ) - ((p.2 : ℝ) : ℂ)) := by
    exact measurable_const.sub hxg
  have hexp2 : Measurable (fun p : ℝ × ℝ =>
      ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) ^ (w - 1)) := by
    have hfun : (fun p : ℝ × ℝ => ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) ^ (w - 1))
        = fun p => if ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) = 0
            then (if (w - 1) = 0 then (1 : ℂ) else 0)
            else Complex.exp (Complex.log ((1 : ℂ) - ((p.2 : ℝ) : ℂ)) * (w - 1)) := by
      funext p
      rw [Complex.cpow_def]
    rw [hfun]
    refine Measurable.ite (hone_sub (measurableSet_singleton 0)) ?_ ?_
    · have hconst : MeasurableSet {p : ℝ × ℝ | (w - 1) = 0} := by
        by_cases h : (w - 1) = 0
        · rw [show {p : ℝ × ℝ | (w - 1) = 0} = Set.univ from
            Set.eq_univ_of_forall fun p => h]
          exact MeasurableSet.univ
        · rw [show {p : ℝ × ℝ | (w - 1) = 0} = ∅ from
            Set.eq_empty_of_forall_notMem fun p hp => h hp]
          exact MeasurableSet.empty
      exact Measurable.ite hconst measurable_const measurable_const
    · exact Complex.measurable_exp.comp
        ((Complex.measurable_log.comp hone_sub).mul measurable_const)
  have hg : Measurable (Function.uncurry (fun t (x : ℝ) =>
      (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (w - 1))) := by
    refine hexp1.mul hexp2
  have hstrong : StronglyMeasurable (Function.uncurry (fun t (x : ℝ) =>
      (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (w - 1))) :=
    hg.stronglyMeasurable
  have hSs : StronglyMeasurable (fun t : ℝ => ∫ x : ℝ,
      (Function.uncurry (fun t (x : ℝ) =>
        (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (w - 1))) (t, x)
      ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    have := StronglyMeasurable.integral_prod_right
      (ν := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun t (x : ℝ) => (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (w - 1)) hstrong
    simpa only [Function.uncurry] using this
  have hfun : (fun t : ℝ => Beta (u t) w)
      = fun t => ∫ x : ℝ,
          (Function.uncurry (fun t (x : ℝ) =>
            (x : ℂ) ^ (u t - 1) * ((1 : ℂ) - (x : ℂ)) ^ (w - 1))) (t, x)
          ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    funext t
    rw [Beta, Complex.betaIntegral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [Function.uncurry]
  rw [hfun]
  exact hSs.measurable

end BandCollapse
