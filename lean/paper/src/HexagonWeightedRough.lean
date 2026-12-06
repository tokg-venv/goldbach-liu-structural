import HexagonRoughCount
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weighted Buchstab counts at the scales in Hexagon -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace BandCollapse
open LiLiuPrereqBuchstab (roughNumbers roughCount mem_roughNumbers)

private theorem roughCount_monotone (z : ℝ) : Monotone (fun x => roughCount x z) := by
  intro a b hab
  apply Finset.card_le_card
  intro n hn
  obtain ⟨pos,le,rough⟩ := mem_roughNumbers.mp hn
  exact mem_roughNumbers.mpr ⟨pos,le.trans hab,rough⟩

private noncomputable def scaledRoughPrefix (u c z t : ℝ) : ℝ :=
  (roughCount ((t*c)*z^u) z : ℝ) * Real.log z / z^u

private theorem scaledRoughPrefix_mono {u c z : ℝ} (hc : 0 < c) (hz : 1 < z) :
    Monotone (scaledRoughPrefix u c z) := by
  intro s t h
  have zp : 0 < z := by linarith
  have p := (Real.rpow_pos_of_pos zp u).le
  unfold scaledRoughPrefix
  apply div_le_div_of_nonneg_right _ p
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos hz).le
  exact_mod_cast roughCount_monotone z (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) p)

private theorem tendsto_rough_prefix_integral {c u T : ℝ} (hc : 0 < c) (hu : 1 < u) (hT : 0 < T)
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun z : ℝ => ∫ t in (0:ℝ)..T, g t * scaledRoughPrefix u c z t)
      atTop (𝓝 (∫ t in (0:ℝ)..T, g t * ((t*c)*buchstab u))) := by
  let K := T*c*buchstab u+1
  have endBound : ∀ᶠ z : ℝ in atTop, scaledRoughPrefix u c z T < K :=
    (hexagon_rough_rescaled_count_limit (mul_pos hT hc) hu).eventually
      (gt_mem_nhds (show T*c*buchstab u<K by dsimp [K]; linarith))
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => |g t| * K)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
    exact (hg.measurable.mul (scaledRoughPrefix_mono hc hz).measurable).aestronglyMeasurable.restrict
  · filter_upwards [endBound,eventually_gt_atTop (1:ℝ)] with z bound hz
    filter_upwards with t ht
    have h := show t ∈ Ioc 0 T by simpa [uIoc_of_le hT.le] using ht
    have nonneg : 0 ≤ scaledRoughPrefix u c z t := by
      unfold scaledRoughPrefix
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hz).le)
        (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg nonneg]
    exact mul_le_mul_of_nonneg_left (((scaledRoughPrefix_mono hc hz) h.2).trans bound.le) (abs_nonneg _)
  · exact (hg.abs.mul_const K).intervalIntegrable 0 T
  · filter_upwards with t ht
    have h := show t ∈ Ioc 0 T by simpa [uIoc_of_le hT.le] using ht
    exact tendsto_const_nhds.mul (hexagon_rough_rescaled_count_limit (mul_pos h.1 hc) hu)


/-- Exact finite partial summation for positive integers with no prime factor
below z. The endpoints in the count are inclusive. -/
private theorem rough_weighted_identity {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T) (z : ℝ)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 1 W) (zero : W T = 0) :
    (∫ t in (0:ℝ)..T, deriv W t * (roughCount (t*Y) z : ℝ)) =
      -∑ n ∈ roughNumbers (T*Y) z, W (n/Y) := by
  classical
  let S := roughNumbers (T*Y) z
  let a := fun n : ℕ => (n:ℝ)/Y
  let term := fun n : ℕ => (Ici (a n)).indicator (deriv W)
  have dc := hW.continuous_deriv (by decide)
  have df := hW.differentiable (by decide)
  have integ (n : ℕ) : IntervalIntegrable (term n) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet).mpr
      ((dc.intervalIntegrable 0 T).1.mono_set Set.inter_subset_right)
  have eqsingle (n : ℕ) (hn : n ∈ S) :
      (∫ t in (0:ℝ)..T, term n t) = -W (a n) := by
    have an : 0 < a n := div_pos (by exact_mod_cast (mem_roughNumbers.mp hn).1) hY
    have le : a n ≤ T := (div_le_iff₀ hY).mpr (mem_roughNumbers.mp hn).2.1
    have sets : Ioc 0 T ∩ Ici (a n) = Icc (a n) T := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ici,Set.mem_Icc]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨an.trans_le h.1,h.2⟩,h.1⟩⟩
    rw [intervalIntegral.integral_of_le hT.le,show term n = _ from rfl,
      setIntegral_indicator measurableSet_Ici,sets,setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le le,intervalIntegral.integral_deriv_eq_sub' W rfl
        (fun t _ => df t) dc.continuousOn,zero,zero_sub]
  have terms (t : ℝ) (ht : t ∈ Icc 0 T) :
      deriv W t * (roughCount (t*Y) z : ℝ) = ∑ n ∈ S, term n t := by
    have eqset : roughNumbers (t*Y) z = S.filter (fun n => a n ≤ t) := by
      ext n
      rw [Finset.mem_filter,mem_roughNumbers]
      change _ ↔ n ∈ roughNumbers (T*Y) z ∧ (n:ℝ)/Y ≤ t
      rw [mem_roughNumbers,div_le_iff₀ hY]
      constructor
      · rintro ⟨np,le,rough⟩
        exact ⟨⟨np,le.trans (mul_le_mul_of_nonneg_right ht.2 hY.le),rough⟩,le⟩
      · rintro ⟨⟨np,_,rough⟩,le⟩
        exact ⟨np,le,rough⟩
    rw [roughCount,eqset,Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : a n ≤ t <;> simp [term, Set.mem_Ici, h]
  calc
    _ = ∫ t in (0:ℝ)..T, ∑ n ∈ S, term n t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact terms t (by simpa [uIcc_of_le hT.le] using ht)
    _ = ∑ n ∈ S, ∫ t in (0:ℝ)..T, term n t :=
      intervalIntegral.integral_finsetSum (fun n _ => integ n)
    _ = -∑ n ∈ S, W (a n) := by rw [Finset.sum_congr rfl eqsingle,Finset.sum_neg_distrib]

/-- Hexagon's smoothed rough-number estimate with prime factors at least z. Compactly supported smooth test functions fit
by choosing T beyond their support. -/
theorem hexagon_weighted_rough_limit {u c T : ℝ} (hu : 1 < u) (hc : 0 < c) (hT : 0 < T)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 1 W) (hWT : W T = 0) :
    Tendsto (fun z : ℝ => (∑ n ∈ roughNumbers (T*(c*z^u)) z, W (n/(c*z^u))) *
      Real.log z / z^u) atTop (𝓝 ((c*buchstab u)*(∫ t in (0:ℝ)..T, W t))) := by
  have dc := hW.continuous_deriv (by decide)
  have df := hW.differentiable (by decide)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := T) (u := fun t : ℝ => t) (u' := fun _ => (1:ℝ))
    (v := W) (v' := deriv W) continuous_id.continuousOn hW.continuous.continuousOn
    (fun x _ => hasDerivAt_id x) (fun x _ => (df x).hasDerivAt) (by simp) (dc.intervalIntegrable ..)
  simp only [hWT,mul_zero,zero_mul,one_mul,sub_zero,zero_sub] at parts
  have limitEq : -(∫ t in (0:ℝ)..T, deriv W t * (t*c*buchstab u)) =
      (c*buchstab u)*(∫ t in (0:ℝ)..T, W t) := by
    simp_rw [show ∀ t : ℝ, deriv W t*(t*c*buchstab u)=(c*buchstab u)*(t*deriv W t) by intro; ring]
    rw [intervalIntegral.integral_const_mul,parts]
    ring
  rw [← limitEq]
  apply (tendsto_rough_prefix_integral hc hu hT (deriv W) dc).neg.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  have hY : 0<c*z^u := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  change -(∫ t in (0:ℝ)..T, deriv W t * scaledRoughPrefix u c z t) = _
  simp_rw [scaledRoughPrefix,mul_assoc _ c,
    show ∀ t : ℝ, deriv W t*((roughCount (t*(c*z^u)) z:ℝ)*Real.log z/z^u) =
      (Real.log z/z^u)*(deriv W t*(roughCount (t*(c*z^u)) z:ℝ)) by intro; ring]
  rw [intervalIntegral.integral_const_mul,rough_weighted_identity hY hT z W hW hWT]
  ring

end BandCollapse
