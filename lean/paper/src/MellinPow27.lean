import MellinPow26

namespace BandCollapse

open MeasureTheory

/-- Measurability of `t ↦ (t : ℂ)^(w-1)` for fixed `w`. -/
theorem measurable_cpow_real_pow (w : ℂ) : Measurable (fun t : ℝ => (t : ℂ) ^ (w - 1)) := by
  have hfun : (fun t : ℝ => (t : ℂ) ^ (w - 1))
      = fun (t : ℝ) => if (t : ℂ) = 0 then (if (w - 1) = 0 then (1 : ℂ) else 0)
          else Complex.exp (Complex.log (t : ℂ) * (w - 1)) := by
    funext t
    rw [Complex.cpow_def]
  rw [hfun]
  have hzero : MeasurableSet {t : ℝ | (t : ℂ) = 0} :=
    Complex.measurable_ofReal (measurableSet_singleton 0)
  have hw : MeasurableSet {t : ℝ | (w - 1) = 0} := by
    by_cases h : (w - 1) = 0
    · rw [show {t : ℝ | (w - 1) = 0} = Set.univ from Set.eq_univ_of_forall fun t => h]
      exact MeasurableSet.univ
    · rw [show {t : ℝ | (w - 1) = 0} = ∅ from
        Set.eq_empty_of_forall_notMem fun t ht => h ht]
      exact MeasurableSet.empty
  refine Measurable.ite hzero ?_ ?_
  · exact Measurable.ite hw measurable_const measurable_const
  · exact Complex.measurable_exp.comp
      ((Complex.measurable_log.comp Complex.measurable_ofReal).mul measurable_const)

/-- **Measurability of `C0C φ`** for measurable `φ`. -/
theorem measurable_C0C {φ : ℝ → ℂ} (hφ : Measurable φ) : Measurable (C0C φ) := by
  have hg : Measurable (Function.uncurry (fun t (u : ℝ) => φ u * φ (u + t))) := by
    have h1 : Measurable (fun p : ℝ × ℝ => φ p.2) := hφ.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ => φ (p.2 + p.1)) :=
      hφ.comp (measurable_snd.add measurable_fst)
    exact h1.mul h2
  have hstrong : StronglyMeasurable (Function.uncurry (fun t (u : ℝ) => φ u * φ (u + t))) :=
    hg.stronglyMeasurable
  have hSs : StronglyMeasurable (fun t : ℝ => ∫ u : ℝ,
      (Function.uncurry (fun t (u : ℝ) => φ u * φ (u + t))) (t, u)
      ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    have := StronglyMeasurable.integral_prod_right
      (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
      (f := fun t (u : ℝ) => φ u * φ (u + t)) hstrong
    simpa only [Function.uncurry] using this
  have hfun : C0C φ = fun t : ℝ => ∫ u : ℝ,
      (Function.uncurry (fun t (u : ℝ) => φ u * φ (u + t))) (t, u)
      ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    funext t
    rw [C0C]
    simp only [Function.uncurry]
  rw [hfun]
  exact hSs.measurable

/-- **Measurability of `J0C φ`** for measurable `φ`. -/
theorem measurable_J0C {φ : ℝ → ℂ} (hφ : Measurable φ) : Measurable (J0C φ) := by
  have hg : Measurable (Function.uncurry (fun t (u : ℝ) =>
      if 0 < u ∧ u ≤ t then φ u * φ (t - u) else 0)) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} := by
      have hA : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
        measurable_snd (measurableSet_Ioi)
      have hB : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := by
        have hEq : {p : ℝ × ℝ | p.2 ≤ p.1} = {p : ℝ × ℝ | 0 ≤ p.1 - p.2} := by
          ext p
          simp only [Set.mem_ofPred_eq]
          constructor <;> intro h <;> linarith
        rw [hEq]
        exact (measurable_fst.sub measurable_snd) measurableSet_Ici
      exact hA.inter hB
    have hval : Measurable (fun p : ℝ × ℝ => φ p.2 * φ (p.1 - p.2)) := by
      exact (hφ.comp measurable_snd).mul (hφ.comp (measurable_fst.sub measurable_snd))
    exact Measurable.ite hset hval measurable_const
  have hstrong : StronglyMeasurable (Function.uncurry (fun t (u : ℝ) =>
      if 0 < u ∧ u ≤ t then φ u * φ (t - u) else 0)) :=
    hg.stronglyMeasurable
  have hSs : StronglyMeasurable (fun t : ℝ => ∫ u : ℝ,
      (Function.uncurry (fun t (u : ℝ) =>
        if 0 < u ∧ u ≤ t then φ u * φ (t - u) else 0)) (t, u)
      ∂(volume : Measure ℝ)) := by
    have := StronglyMeasurable.integral_prod_right
      (ν := (volume : Measure ℝ))
      (f := fun t (u : ℝ) => if 0 < u ∧ u ≤ t then φ u * φ (t - u) else 0) hstrong
    simpa only [Function.uncurry] using this
  have hfun : J0C φ = fun t : ℝ => ∫ u : ℝ,
      (Function.uncurry (fun t (u : ℝ) =>
        if 0 < u ∧ u ≤ t then φ u * φ (t - u) else 0)) (t, u)
      ∂(volume : Measure ℝ) := by
    funext t
    show (∫ u in Set.Ioc (0 : ℝ) t, φ u * φ (t - u))
        = ∫ u : ℝ, (Function.uncurry (fun t (u : ℝ) =>
            if 0 < u ∧ u ≤ t then φ u * φ (t - u) else 0)) (t, u) ∂(volume : Measure ℝ)
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.uncurry, Set.indicator, Set.mem_Ioc]
  rw [hfun]
  exact hSs.measurable

/-- **Measurability of the second contour integrand `cB`.** -/
theorem aestronglyMeasurable_cB {Φ : ℝ → ℂ} {σ M : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hσw : 2 * σ = w.re)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) :
    AEStronglyMeasurable (cB Φ σ w) (volume : Measure ℝ) := by
  have hc : 0 < σ / 2 := by positivity
  have h1 : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_mellin_vertical (c := σ / 2) hc hsupp hcont hM (by linarith)
  have h2 : Continuous (fun t : ℝ =>
      mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) :=
    h1.comp (by continuity)
  have hshift : ∀ t : ℝ, w - ((σ : ℂ) + (t : ℂ) * Complex.I)
      = (σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I := by
    intro t
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  have hu : Measurable (fun t : ℝ => (1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hcc : Continuous (fun t : ℝ => (1 / 2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      continuity
    exact hcc.measurable
  have hv : Measurable (fun t : ℝ =>
      (1 / 2 : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - w) := by
    have hcc : Continuous (fun t : ℝ =>
        (1 / 2 : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - w) := by
      continuity
    exact hcc.measurable
  have h3 : Measurable (fun t : ℝ => Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
      (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) :=
    measurable_beta_both hu hv
  have h2' : AEStronglyMeasurable (fun t : ℝ =>
      mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))) (volume : Measure ℝ) := by
    have h2a : AEStronglyMeasurable (fun t : ℝ =>
        mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) (volume : Measure ℝ) :=
      h2.aestronglyMeasurable
    exact h2a.congr (Filter.Eventually.of_forall fun t => by
      show mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)
        = mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
      rw [hshift t])
  have hfun : cB Φ σ w = fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
        * Beta (1 / 2 - ((σ : ℂ) + (t : ℂ) * Complex.I))
            (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I) - w)) := rfl
  rw [hfun]
  exact h1.aestronglyMeasurable.mul (h2'.mul h3.aestronglyMeasurable)

/-- **Measurability of the third contour integrand `cAsym`.** -/
theorem aestronglyMeasurable_cAsym {Φ : ℝ → ℂ} {σ M : ℝ} {w : ℂ}
    (hσ : 0 < σ) (hσw : 2 * σ = w.re)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hcont : Continuous Φ) (hM : ∀ x : ℝ, ‖Φ x‖ ≤ M) :
    AEStronglyMeasurable (cAsym Φ σ w) (volume : Measure ℝ) := by
  have hc : 0 < σ / 2 := by positivity
  have h1 : Continuous (fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_mellin_vertical (c := σ / 2) hc hsupp hcont hM (by linarith)
  have h2 : Continuous (fun t : ℝ =>
      mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) :=
    h1.comp (by continuity)
  have hshift : ∀ t : ℝ, w - ((σ : ℂ) + (t : ℂ) * Complex.I)
      = (σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I := by
    intro t
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  have hu : Measurable (fun t : ℝ =>
      (1 / 2 : ℂ) - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hcc : Continuous (fun t : ℝ =>
        (1 / 2 : ℂ) - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      continuity
    exact hcc.measurable
  have h3 : Measurable (fun t : ℝ => Beta (1 / 2 - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) w) :=
    measurable_beta_both hu measurable_const
  have h2' : AEStronglyMeasurable (fun t : ℝ =>
      mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))) (volume : Measure ℝ) := by
    have h2a : AEStronglyMeasurable (fun t : ℝ =>
        mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)) (volume : Measure ℝ) :=
      h2.aestronglyMeasurable
    exact h2a.congr (Filter.Eventually.of_forall fun t => by
      show mellin Φ ((σ : ℂ) + ((w.im - t : ℝ) : ℂ) * Complex.I)
        = mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
      rw [hshift t])
  have hfun : cAsym Φ σ w = fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
      * (mellin Φ (w - ((σ : ℂ) + (t : ℂ) * Complex.I))
        * Beta (1 / 2 - w + ((σ : ℂ) + (t : ℂ) * Complex.I)) w) := rfl
  rw [hfun]
  exact h1.aestronglyMeasurable.mul (h2'.mul h3.aestronglyMeasurable)

end BandCollapse
