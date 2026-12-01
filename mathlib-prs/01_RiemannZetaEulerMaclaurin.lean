import Mathlib

/-!
# Euler–Maclaurin continuation and strip bounds for the Riemann zeta function

Candidate PR for `Mathlib/NumberTheory/LSeries/RiemannZeta.lean` (or a new file
`Mathlib/NumberTheory/LSeries/RiemannZetaBounds.lean`).

## Main results

* `riemannZeta_eq_sub_mul_integral_fract`: for `0 < s.re` and `s ≠ 1`,
  `riemannZeta s = s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), (Int.fract x : ℂ) * (x : ℂ) ^ (-(s + 1))`.
* `norm_riemannZeta_le_of_re_pos`: for `0 < a ≤ s.re` and `s ≠ 1`,
  `‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / a`.
* `norm_riemannZeta_strip_le`: linear vertical growth `‖riemannZeta (σ + t * I)‖ ≤ C * (1 + |t|)`
  uniformly for `σ ∈ [a, b]` (`0 < a`) and `1 ≤ |t|`.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace RiemannZetaEulerMaclaurin

/-- The indicator fractional-part function `1_{(1, ∞)}(x) · {x}` (complex-valued). -/
private noncomputable def fractInd (x : ℝ) : ℂ :=
  if 1 < x then ((Int.fract x : ℝ) : ℂ) else 0

/-- The Euler–Maclaurin remainder integral `∫_1^∞ {x} x^{-(s+1)} dx`. -/
private noncomputable def zetaFractInt (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

private lemma zetaFractInt_eq_mellin (s : ℂ) : zetaFractInt s = mellin fractInd (-s) := by
  unfold zetaFractInt mellin
  simp only [smul_eq_mul]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ hx =>
    Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
  have hrew : (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-s - 1) * fractInd x)
      = ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) * fractInd x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi (1 : ℝ))
      (t := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => (x : ℂ) ^ (-s - 1) * fractInd x)
      measurableSet_Ioi hsub ?_
    intro x hx
    have hnot : ¬ (1 : ℝ) < x := hx.2
    simp [fractInd, hnot]
  rw [hrew]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx1 : (1 : ℝ) < x := hx
  simp only [fractInd, ite_eq_left_iff.mpr (fun h => absurd hx1 h),
    show -(s + 1) = -s - 1 by ring]
  ring

private lemma locallyIntegrableOn_fractInd : LocallyIntegrableOn fractInd (Set.Ioi (0 : ℝ)) := by
  have hmeas : Measurable fractInd := by
    unfold fractInd
    exact Measurable.ite measurableSet_Ioi
      (Complex.continuous_ofReal.measurable.comp measurable_fract) measurable_const
  have hbound : ∀ x : ℝ, ‖fractInd x‖ ≤ 1 := by
    intro x
    unfold fractInd
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x)]
      exact (Int.fract_lt_one x).le
    · simp
  intro x _
  refine ⟨Set.Ioo (x - 1) (x + 1),
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩), ?_⟩
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (x - 1) (x + 1)) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  exact hconst.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hbound)

/-- The Euler–Maclaurin remainder integral is holomorphic on `Re s > 0`. -/
theorem differentiableAt_integral_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (fun z : ℂ => ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))) s := by
  have hmell : DifferentiableAt ℂ (mellin fractInd) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      locallyIntegrableOn_fractInd ?_ ?_ ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [show -(0 : ℝ) = 0 by norm_num, Real.rpow_zero, norm_one, mul_one]
      simp only [fractInd, ite_eq_left_iff.mpr (fun h => absurd hx h),
        Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x)]
      exact (Int.fract_lt_one x).le
    · simp [hs]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
      have hnot : ¬ (1 : ℝ) < x := not_lt.mpr hx.2.le
      simp only [fractInd, ite_eq_right_iff.mpr (fun h => absurd h hnot), norm_zero]
      positivity
    · simp
  have hfun : (fun z : ℂ =>
      ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))) =
      fun z : ℂ => mellin fractInd (-z) := funext zetaFractInt_eq_mellin
  rw [hfun]
  exact hmell.comp s differentiableAt_id.neg

/-- Integrability of `{x} x^{-(s+1)}` on `(1, ∞)` for `Re s > 0`. -/
theorem integrableOn_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : Measurable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fract
    have h2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      intro x hx
      refine (Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) ?_).continuousWithinAt
      exact Or.inr (ne_of_gt (lt_trans zero_lt_one hx))
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  calc Int.fract x * x ^ (-(s.re + 1))
      ≤ 1 * x ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le (Real.rpow_nonneg hx0.le _)
    _ = x ^ (-(s.re + 1)) := one_mul _

private lemma ofReal_cpow_add {x : ℝ} (hx : 0 < x) (a b : ℂ) :
    (x : ℂ) ^ (a + b) = (x : ℂ) ^ a * (x : ℂ) ^ b :=
  Complex.cpow_add a b (by exact_mod_cast hx.ne')

private lemma unit_interval_fract_cpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    -s * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      = (1 / (s - 1)) * ((((n + 1 : ℕ) : ℂ) ^ (1 - s)) - ((n : ℂ) ^ (1 - s)))
        + (((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcongr : (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      = ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hx_pos : (0 : ℝ) < x := lt_trans hn_pos hx.1
    have hfl : ⌊x⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · exact_mod_cast hx.1.le
      · push_cast at hx; exact_mod_cast hx.2
    have hfr : Int.fract x = x - (n : ℝ) := by rw [Int.fract, hfl, Int.cast_natCast]
    rw [hfr, Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul]
    congr 1
    calc (x : ℂ) * (x : ℂ) ^ (-(s + 1))
        = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = (x : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (ofReal_cpow_add hx_pos 1 (-(s + 1))).symm
      _ = (x : ℂ) ^ (-s) := by congr 1; ring
  rw [hcongr]
  let G : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (1 - s) / (1 - s) + (n : ℂ) * (x : ℂ) ^ (-s) / s
  have h1ms : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt G ((x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hx.1
    have hre_pos : 0 < ((x : ℂ)).re := by exact_mod_cast hx_pos
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s))
        ((1 - s) * (x : ℂ) ^ ((1 - s) - 1)) x := by
      have hd := ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) (Or.inl hre_pos)).comp_ofReal
      simpa [mul_one] using hd
    have h1' : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have hd := h1.div_const (1 - s)
      convert hd using 1
      have hexp : (1 - s) - 1 = -s := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1ms]
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s))
        ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hd := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) (Or.inl hre_pos)).comp_ofReal
      simpa [mul_one] using hd
    have h2' : HasDerivAt (fun y : ℝ => (n : ℂ) * (y : ℂ) ^ (-s) / s)
        (-((n : ℂ) * (x : ℂ) ^ (-(s + 1)))) x := by
      have hd := (h2.const_mul (n : ℂ)).div_const s
      convert hd using 1
      have hexp : -s - 1 = -(s + 1) := by ring
      rw [hexp]
      field_simp [hs0]
    have hsum : HasDerivAt G ((x : ℂ) ^ (-s) + -((n : ℂ) * (x : ℂ) ^ (-(s + 1)))) x :=
      h1'.add h2'
    rwa [← sub_eq_add_neg] at hsum
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-(s + 1)))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hx.1
    have hc1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s)) x :=
      Complex.continuousAt_ofReal_cpow_const x (-s) (Or.inr hx_pos.ne')
    have hc2 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr hx_pos.ne')
    exact (hc1.sub (continuousAt_const.mul hc2)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, Complex.ofReal_natCast]
  have hmul_n : (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 - s) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
    calc ((n : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (-s)
        = ((n : ℝ) : ℂ) ^ (1 : ℂ) * ((n : ℝ) : ℂ) ^ (-s) := by rw [Complex.cpow_one]
      _ = ((n : ℝ) : ℂ) ^ ((1 : ℂ) + -s) := (ofReal_cpow_add hn_pos 1 (-s)).symm
      _ = ((n : ℝ) : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
  have hmul_n1 : ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) = ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
    calc (((n + 1 : ℕ) : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)
        = (((n + 1 : ℕ) : ℝ) : ℂ) ^ (1 : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
            rw [Complex.cpow_one]
      _ = (((n + 1 : ℕ) : ℝ) : ℂ) ^ ((1 : ℂ) + -s) := (ofReal_cpow_add hn1_pos 1 (-s)).symm
      _ = (((n + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
  have hsub_n1 : (n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)
      = ((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    have h1 : (n : ℂ) = ((n + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
    rw [h1, sub_mul, one_mul, hmul_n1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  calc -s * ((((n + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) + (n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) / s) -
          ((n : ℂ) ^ (1 - s) / (1 - s) + (n : ℂ) * (n : ℂ) ^ (-s) / s))
      = (-s / (1 - s)) * (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) -
          ((n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) * (n : ℂ) ^ (-s)) := by
        field_simp [hs0, h1ms]; ring
    _ = (-s / (1 - s)) * (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) -
          ((((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) - (n : ℂ) ^ (1 - s)) := by
        rw [hsub_n1, hmul_n]
    _ = (1 / (s - 1)) * (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) +
          ((n + 1 : ℕ) : ℂ) ^ (-s) := by
        field_simp [h1ms, hs1']; ring

private lemma riemannZeta_eq_sub_mul_integral_fract_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaFractInt s := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hspos : 0 < s.re := by linarith
  have hint_full : IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := integrableOn_fract_mul_cpow hspos
  have hint_seg : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
        volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint_full.mono_set (fun _ hx => lt_of_le_of_lt ha hx.1)
  have hpart : ∀ M : ℕ,
      -s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
          ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
        = (1 / (s - 1)) * ((((M + 1 : ℕ) : ℂ) ^ (1 - s)) - 1) +
          ((∑ k ∈ Finset.range (M + 2), 1 / (k : ℂ) ^ s) - 1) := by
    intro M
    induction M with
    | zero =>
      simp only [Nat.cast_one, intervalIntegral.integral_same, mul_zero, sub_self,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
        Complex.zero_cpow hs0, div_zero, Complex.one_cpow, div_one, add_zero]
    | succ m ih =>
      have hsplit : (∫ x in (1 : ℝ)..((m + 1 + 1 : ℕ) : ℝ),
            ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
          = (∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ),
              ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) +
            (∫ x in ((m + 1 : ℕ) : ℝ)..((m + 1 + 1 : ℕ) : ℝ),
              ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact hint_seg 1 ((m + 1 : ℕ) : ℝ) (le_refl 1) (by exact_mod_cast Nat.succ_pos m)
        · exact hint_seg ((m + 1 : ℕ) : ℝ) ((m + 1 + 1 : ℕ) : ℝ)
            (by exact_mod_cast Nat.succ_pos m) (by push_cast; linarith)
      rw [hsplit, mul_add, ih, unit_interval_fract_cpow (Nat.succ_pos m) hs0 hs1]
      have hsum_succ : (∑ k ∈ Finset.range (m + 1 + 2), 1 / (k : ℂ) ^ s)
          = (∑ k ∈ Finset.range (m + 2), 1 / (k : ℂ) ^ s) + 1 / ((m + 2 : ℕ) : ℂ) ^ s := by
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_range_succ]
      have hneg_pow : (((m + 1 + 1 : ℕ) : ℂ) ^ (-s)) = 1 / ((m + 2 : ℕ) : ℂ) ^ s := by
        rw [Complex.cpow_neg, one_div]
      rw [hsum_succ, hneg_pow]
      ring
  have hlim_lhs : Tendsto (fun M : ℕ =>
      -s * (∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
        ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))))
      atTop (𝓝 (-s * zetaFractInt s)) := by
    have ht1 : Tendsto (fun b : ℝ => ∫ x in (1 : ℝ)..b,
        ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
        atTop (𝓝 (zetaFractInt s)) :=
      intervalIntegral_tendsto_integral_Ioi 1 hint_full tendsto_id
    exact (ht1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (-s)
  have hlim_pow : Tendsto (fun M : ℕ => (((M + 1 : ℕ) : ℂ) ^ (1 - s))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun M : ℕ => ‖(((M + 1 : ℕ) : ℂ) ^ (1 - s))‖)
        = fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by
      funext M
      have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      rw [show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre : (1 - s).re = -(s.re - 1) := by rw [Complex.sub_re, Complex.one_re]; ring
      rw [hre]
    rw [hnorm]
    exact (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - 1)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_sum : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 2), 1 / (k : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    have hsumm : Summable (fun k : ℕ => 1 / (k : ℂ) ^ s) := by
      have h := Real.summable_nat_rpow_inv.mpr hs
      refine Summable.of_norm_bounded (g := fun k : ℕ => ((k : ℝ) ^ s.re)⁻¹) h (fun k => ?_)
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, norm_zero]
        positivity
      · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        rw [norm_div, norm_one, show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hkpos, one_div]
    have hhas : HasSum (fun k : ℕ => 1 / (k : ℂ) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]
      exact hsumm.hasSum
    exact hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have hlim_rhs : Tendsto (fun M : ℕ =>
      (1 / (s - 1)) * ((((M + 1 : ℕ) : ℂ) ^ (1 - s)) - 1) +
        ((∑ k ∈ Finset.range (M + 2), 1 / (k : ℂ) ^ s) - 1))
      atTop (𝓝 ((1 / (s - 1)) * (0 - 1) + (riemannZeta s - 1))) :=
    ((hlim_pow.sub tendsto_const_nhds).const_mul _).add (hlim_sum.sub tendsto_const_nhds)
  have heq : -s * zetaFractInt s = (1 / (s - 1)) * (0 - 1) + (riemannZeta s - 1) := by
    refine tendsto_nhds_unique hlim_lhs ?_
    simpa only [← hpart] using hlim_rhs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h2 : riemannZeta s = -s * zetaFractInt s + 1 / (s - 1) + 1 := by linear_combination -heq
  rw [h2]
  field_simp [hs1']
  ring

private lemma isPreconnected_rightHalfPlane_punctured :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ U) →
      JoinedIn U a b := by
    intro a b h
    refine ⟨{
      toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => h t t.2⟩
  have hconv_pos : ∀ x y t : ℝ, 0 < x → 0 < y → t ∈ Set.Icc (0 : ℝ) 1 →
      0 < (1 - t) * x + t * y := by
    intro x y t hx hy ht
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1mt : 0 ≤ 1 - t := by linarith [ht.2]
      linarith [mul_nonneg h1mt hx.le, mul_pos htpos hy]
  let c : ℂ := 2 + Complex.I
  have hcU : c ∈ U := by
    refine ⟨by simp [c], fun h => ?_⟩
    have := congrArg Complex.im h
    simp [c] at this
  have hjoin_c : ∀ z ∈ U, JoinedIn U z c := by
    intro z hz
    by_cases him : z.im = 0
    · have hzre1 : z.re ≠ 1 := fun hre => hz.2 (Complex.ext hre (by simp [him]))
      have h1 : JoinedIn U z (z + Complex.I) := by
        refine hseg z (z + Complex.I) (fun t _ => ?_)
        have hre : ((1 - t) • z + t • (z + Complex.I)).re = z.re := by
          simp [Complex.real_smul]; ring
        refine ⟨by rw [hre]; exact hz.1, fun heq => hzre1 ?_⟩
        have h := congrArg Complex.re heq
        rw [hre, Complex.one_re] at h
        exact h
      have h2 : JoinedIn U (z + Complex.I) c := by
        refine hseg (z + Complex.I) c (fun t ht => ?_)
        have hre : ((1 - t) • (z + Complex.I) + t • c).re = (1 - t) * z.re + t * 2 := by
          simp [c, Complex.real_smul]
        have him' : ((1 - t) • (z + Complex.I) + t • c).im = 1 := by
          simp [c, Complex.real_smul, him]
        refine ⟨by rw [hre]; exact hconv_pos z.re 2 t hz.1 (by norm_num) ht, fun heq => ?_⟩
        have h := congrArg Complex.im heq
        rw [him', Complex.one_im] at h
        norm_num at h
      exact h1.trans h2
    · let m : ℂ := 2 + (z.im : ℂ) * Complex.I
      have h1 : JoinedIn U z m := by
        refine hseg z m (fun t ht => ?_)
        have hre : ((1 - t) • z + t • m).re = (1 - t) * z.re + t * 2 := by
          simp [m, Complex.real_smul]
        have him' : ((1 - t) • z + t • m).im = z.im := by
          simp [m, Complex.real_smul]; ring
        refine ⟨by rw [hre]; exact hconv_pos z.re 2 t hz.1 (by norm_num) ht, fun heq => him ?_⟩
        have h := congrArg Complex.im heq
        rw [him', Complex.one_im] at h
        exact h
      have h2 : JoinedIn U m c := by
        refine hseg m c (fun t _ => ?_)
        have hre : ((1 - t) • m + t • c).re = 2 := by
          simp [m, c, Complex.real_smul]; ring
        refine ⟨by rw [hre]; norm_num, fun heq => ?_⟩
        have h := congrArg Complex.re heq
        rw [hre, Complex.one_re] at h
        norm_num at h
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨c, hcU, fun z hz => (hjoin_c z hz).symm⟩
  exact hpc.isConnected.isPreconnected

/-- **Euler–Maclaurin formula for `riemannZeta` on `Re s > 0, s ≠ 1`:**
`ζ(s) = s / (s - 1) - s * ∫_1^∞ {x} x^{-(s+1)} dx`. -/
theorem riemannZeta_eq_sub_mul_integral_fract {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let F : ℂ → ℂ := fun z => z / (z - 1) - z * zetaFractInt z
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hAnZ : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono (fun _ hz => hz.2)
  have hAnF : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w / (w - 1)) z :=
      differentiableAt_id.div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz.2)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w * zetaFractInt w) z :=
      differentiableAt_id.mul (differentiableAt_integral_fract_mul_cpow hz.1)
    exact (h1.sub h2).differentiableWithinAt
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] F := by
    refine eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re))
      (fun _ hz => riemannZeta_eq_sub_mul_integral_fract_of_one_lt hz)
  exact hAnZ.eqOn_of_preconnected_of_eventuallyEq hAnF
    isPreconnected_rightHalfPlane_punctured h2U hev ⟨hs, hs1⟩

/-- **Explicit norm bound for `riemannZeta` on `Re s ≥ a > 0, s ≠ 1`:**
`‖ζ(s)‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / a`. -/
theorem norm_riemannZeta_le_of_re_pos {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / a := by
  have hs0 : 0 < s.re := lt_of_lt_of_le ha hs
  rw [riemannZeta_eq_sub_mul_integral_fract hs0 hs1]
  have hint_bound :
      ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ 1 / a := by
    have h1 := norm_integral_le_integral_norm
      (f := fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(a + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have h2 : ∫ x in Set.Ioi (1 : ℝ), ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-(a + 1)) := by
      refine setIntegral_mono_on (integrableOn_fract_mul_cpow hs0).norm hdom measurableSet_Ioi
        (fun x hx => ?_)
      have hx1 : (1 : ℝ) < x := hx
      have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (-(s + 1)).re = -(s.re + 1) := by simp
      rw [hre]
      calc Int.fract x * x ^ (-(s.re + 1))
          ≤ 1 * x ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le (Real.rpow_nonneg hx0.le _)
        _ = x ^ (-(s.re + 1)) := one_mul _
        _ ≤ x ^ (-(a + 1)) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have h3 : ∫ x in Set.Ioi (1 : ℝ), x ^ (-(a + 1)) = 1 / a := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -(a + 1) < -1) zero_lt_one, Real.one_rpow]
      have ha' : a ≠ 0 := ha.ne'
      have hden : -(a + 1) + 1 = -a := by ring
      rw [hden]
      field_simp [ha']
    exact le_trans h1 (le_trans h2 h3.le)
  calc ‖s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖
      ≤ ‖s / (s - 1)‖ +
          ‖s * ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ +
          ‖s‖ * ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ := by
        rw [norm_div, norm_mul]
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * (1 / a) := by gcongr
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ / a := by ring

/-- **Linear growth of `riemannZeta` in vertical strips `a ≤ σ ≤ b`, `|t| ≥ 1` (`0 < a`).** -/
theorem norm_riemannZeta_strip_le {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) := by
  let C : ℝ := (1 + 1 / a) * max b 1
  have hCpos : 0 < C :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_right b 1))
  refine ⟨C, hCpos, fun σ hσ t ht => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs1 : s ≠ 1 := by
    intro heq
    have := congrArg Complex.im heq
    simp [hs_im] at this
    rw [this, abs_zero] at ht
    linarith
  have hbase := norm_riemannZeta_le_of_re_pos ha (by rw [hs_re]; exact hσ.1) hs1
  have hsm1 : (1 : ℝ) ≤ ‖s - 1‖ := by
    have him : (s - 1).im = t := by simp [hs_im]
    calc (1 : ℝ) ≤ |t| := ht
      _ = |(s - 1).im| := by rw [him]
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
  have hdiv : ‖s‖ / ‖s - 1‖ ≤ ‖s‖ := div_le_self (norm_nonneg s) hsm1
  have hsnorm : ‖s‖ ≤ max b 1 * (1 + |t|) := by
    have hσnn : 0 ≤ σ := le_trans ha.le hσ.1
    have h1 : ‖s‖ ≤ |σ| + |t| := by
      calc ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + |t| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg hσnn] at h1
    have hb1 : σ ≤ max b 1 := le_trans hσ.2 (le_max_left b 1)
    have ht1 : |t| ≤ max b 1 * |t| := by nlinarith [le_max_right b 1, abs_nonneg t]
    nlinarith [h1, hb1, ht1]
  calc ‖riemannZeta s‖
      ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / a := hbase
    _ ≤ ‖s‖ + ‖s‖ / a := by linarith
    _ = (1 + 1 / a) * ‖s‖ := by ring
    _ ≤ (1 + 1 / a) * (max b 1 * (1 + |t|)) :=
        mul_le_mul_of_nonneg_left hsnorm (by positivity)
    _ = C * (1 + |t|) := by simp only [C]; ring

end RiemannZetaEulerMaclaurin
