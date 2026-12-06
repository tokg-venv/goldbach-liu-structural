import CertificateEnergySums

/-! # Strictly positive energies from the first two archived knots -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private theorem first_physical_mass_pos {a b v α : ℝ} (ha : 0<a) (hab : a<b) (hv : v≠0) :
    0 < ∫ m in Set.Icc a b, m^(2*α)/(1+m^(-2*((1/8:ℝ)-α))) * ((0-(v-0)/(b-a)*(a+m))/2)^2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hab
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab.le]
    have hc : ∀ x ∈ Set.Icc a b, 0<x := fun _ hx => ha.trans_le hx.1
    apply ContinuousOn.mul
    · exact (continuousOn_id.rpow_const fun x hx => Or.inl (hc x hx).ne').div
        (continuousOn_const.add (continuousOn_id.rpow_const fun x hx => Or.inl (hc x hx).ne'))
        (fun x hx => (add_pos zero_lt_one (Real.rpow_pos_of_pos (hc x hx) _)).ne')
    · fun_prop
  · intro x hx
    have hpos := ha.trans hx.1
    have weight := div_pos (Real.rpow_pos_of_pos hpos (2*α))
      (add_pos zero_lt_one (Real.rpow_pos_of_pos hpos (-2*((1/8:ℝ)-α))))
    apply mul_pos weight (sq_pos_of_ne_zero ?_)
    simp only [sub_zero,zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hv (sub_pos.mpr hab).ne')
      (add_pos ha hpos).ne')) (by norm_num)

private theorem first_slope_mass_pos {N a b v α : ℝ} (hN : 0<N) (ha : 0<a)
    (hab : a<b) (hv : v≠0) :
    0 < (v/(b-a))^2*(∫ x in Set.Icc a b, rieszIntervalWeight N α (1/8) a x) := by
  apply mul_pos (sq_pos_of_ne_zero (div_ne_zero hv (sub_pos.mpr hab).ne')) _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos (f:=rieszIntervalWeight N α (1/8) a)
    ((rieszIntervalWeight_continuous hN ha α (1/8)).intervalIntegrable (μ:=volume) a b)
    (rieszIntervalWeight_pos hN ha α (1/8)) hab

private theorem sum_cells_pos {f : ℕ → ℝ} {n : ℕ} (hn : 0<n) (h0 : 0<f 0)
    (h : ∀ i ∈ Finset.range n, 0≤f i) : 0 < ∑ i ∈ Finset.range n, f i :=
  h0.trans_le (Finset.single_le_sum h (Finset.mem_range.mpr hn))

/-- A nonzero second coefficient, together with the zero first coefficient,
forces positive energy on the first mesh cell of each window. -/
theorem packed_energies_pos_of_first_cell {d : SectionSevenData} (hn : 0<d.modulus)
    (valid : d.admissible=true) (α : ℝ)
    (hf : 0<d.lowerNodes.lastIndex ∧ d.lowerValues.val 1≠0)
    (hg : 0<d.upperNodes.lastIndex ∧ d.upperValues.val 1≠0) :
    0<d.lowerEnergy α (1/8) ∧ 0<d.upperEnergy α (1/8) := by
  rw [packed_lowerEnergy_sum d hn valid,packed_upperEnergy_sum d hn valid]
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at valid
  have f := sampleVector_strictMono valid.1.1
  have g := sampleVector_strictMono valid.1.2
  have span := f.monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
    (by simp [SampleVector.lastIndex]) (Nat.zero_le d.lowerNodes.lastIndex)
  have fa := Rat.cast_pos (K:=ℝ) |>.mpr valid.2.2.2.1
  have ga := Rat.cast_pos (K:=ℝ) |>.mpr ((div_pos (valid.2.2.2.1.trans_le span)
    (by exact_mod_cast hn : 0<(d.modulus:ℚ))).trans valid.2.2.2.2.1)
  have hN : (0:ℝ)<d.modulus := by exact_mod_cast hn
  constructor
  · apply div_pos _ (by positivity)
    apply sum_cells_pos hf.1
    · unfold SectionSevenData.cellMass
      simp only [ite_true,Nat.zero_add,valid.2.2.2.2.2.1,Rat.cast_zero]
      exact first_physical_mass_pos fa (Rat.cast_lt.mpr (f (Nat.zero_le _) hf.1 (by decide : 0<1)))
        (by exact_mod_cast hf.2)
    · intro i hi
      have left := fa.trans_le (Rat.cast_le.mpr (f.monotoneOn (Nat.zero_le _)
        (Finset.mem_range.mp hi).le (Nat.zero_le i)))
      apply setIntegral_nonneg measurableSet_Icc
      intro x hx
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (left.trans_le hx.1).le _)
        (by have h := Real.rpow_nonneg (left.trans_le hx.1).le (-2*((1/8:ℝ)-α)); linarith)) (sq_nonneg _)
  · apply div_pos _ (by positivity)
    apply sum_cells_pos hg.1
    · change 0 < (((d.upperValues.val 1:ℝ)-(d.upperValues.val 0:ℝ))/
          ((d.upperNodes.val 1:ℝ)-(d.upperNodes.val 0:ℝ)))^2 *
          (∫ x in Set.Icc (d.upperNodes.val 0:ℝ) (d.upperNodes.val 1:ℝ),
            rieszIntervalWeight d.modulus α (1/8) (d.upperNodes.val 0) x)
      rw [valid.2.2.2.2.2.2.2.1,Rat.cast_zero,sub_zero]
      exact first_slope_mass_pos hN ga
        (Rat.cast_lt.mpr (g (Nat.zero_le _) hg.1 (by decide : 0<1))) (by exact_mod_cast hg.2)
    · intro i hi
      exact mul_nonneg (sq_nonneg _) (integral_nonneg fun x => (rieszIntervalWeight_pos hN ga α (1/8) x).le)

end BandCollapse
