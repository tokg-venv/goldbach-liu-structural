import PLogDerivBounds
import ContourIntegrableP
import ContourIntegrableK
import KAppendixHilbertSchmidt

/-! # The finite-rank P kernel on arbitrary square-integrable contour data -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse
attribute [local instance] Classical.propDecidable

private def pCharLine {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  if χ.Odd then gchi N χ s / (1+s) else 0

private theorem pCharLine_memLp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun t => pCharLine χ (onLine σ t)) 2 := by
  by_cases hχ : χ.Odd
  · obtain ⟨C,hC,H⟩ := exists_gchi_log_bound_strip (N := N) (b := σ) hσ
    let A := 2*C*(Real.log 2+4)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hcont : Continuous (fun t => pCharLine χ (onLine σ t)) := by
      simp only [pCharLine,hχ,ite_true]
      exact (continuous_gchi_onLine hσ (differentiableOn_gchi_of_ne_one (oddCharacter_ne_one hχ))).div
        (by unfold onLine; fun_prop) (fun t => one_add_onLine_ne hσ.le t)
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    apply (integrable_inv_rpow_three_halves.const_mul (A^2)).mono' (hcont.norm.pow 2).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    let y := 1+|t|
    have hy : 1 ≤ y := by dsimp [y]; linarith [abs_nonneg t]
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    have hyq := Real.one_le_rpow hy (by norm_num : 0 ≤ (1/4 : ℝ))
    have hlog : Real.log (|t|+2) ≤ (Real.log 2+4) * y^(1/4 : ℝ) := by
      calc _ ≤ Real.log (2*y) := Real.log_le_log (by positivity) (by dsimp [y]; linarith [abs_nonneg t])
        _ = Real.log 2+Real.log y := Real.log_mul (by norm_num) hy0.ne'
        _ ≤ _ := by nlinarith [log_le_four_mul_rpow_quarter hy, mul_le_mul_of_nonneg_left hyq hlog2]
    have hden := one_add_abs_le_two_norm_one_add_onLine hσ t
    have hd : 0 < ‖(1:ℂ)+onLine σ t‖ := norm_pos_iff.mpr (one_add_onLine_ne hσ.le t)
    have hU : ‖pCharLine χ (onLine σ t)‖ ≤ A * y ^ (-(3/4) : ℝ) := by
      have h1 := (H (oddCharacter_ne_one hχ) σ ⟨le_rfl,le_rfl⟩ t).trans (mul_le_mul_of_nonneg_left hlog hC.le)
      have hyq' : y^(1/4 : ℝ) = y^(-(3/4) : ℝ)*y := by
        rw [show (1/4 : ℝ) = -(3/4)+1 by norm_num, Real.rpow_add hy0, Real.rpow_one]
      rw [hyq'] at h1
      simp only [pCharLine,hχ,ite_true,norm_div,div_le_iff₀ hd]
      calc _ ≤ C*((Real.log 2+4)*(y^(-(3/4) : ℝ)*y)) := h1
        _ ≤ C*((Real.log 2+4)*(y^(-(3/4) : ℝ)*(2*‖(1:ℂ)+onLine σ t‖))) := by gcongr
        _ = _ := by dsimp [A]; ring
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (pow_le_pow_left₀ (norm_nonneg _) hU 2).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hy0.le,← Real.rpow_neg hy0.le]
    congr 2; norm_num
  · simp [pCharLine,hχ]

private theorem pKernel_rank_sum {N : ℕ} [NeZero N] (s z : ℂ) :
    Pkernel N s z = (2/(N.totient : ℂ))*∑ χ : DirichletCharacter ℂ N,
      pCharLine χ s * starRingEnd ℂ (pCharLine χ z) := by
  rw [Pkernel_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases hχ : χ.Odd
  · simp only [pCharLine,hχ,ite_true,PkernelTerm,map_div₀,map_add,map_one,div_mul_div_comm]
  · simp [pCharLine,hχ]

/-- The P kernel is Hilbert–Schmidt on any two positive vertical lines. -/
theorem memLp_Pkernel_two {N : ℕ} [NeZero N] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MemLp (fun p : ℝ × ℝ => Pkernel N (onLine α p.1) (onLine β p.2)) 2 (volume.prod volume) := by
  let term := fun (χ : DirichletCharacter ℂ N) (p : ℝ × ℝ) =>
    pCharLine χ (onLine α p.1) * starRingEnd ℂ (pCharLine χ (onLine β p.2))
  have hi (χ : DirichletCharacter ℂ N) : MemLp (term χ) 2 (volume.prod volume) := by
    have hm := pCharLine_memLp χ hβ
    have hb : MemLp (fun t => starRingEnd ℂ (pCharLine χ (onLine β t))) 2 :=
      hm.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
        (ae_of_all _ fun _ => (RCLike.norm_conj _).symm)
    exact memLp_two_mul_prod (E := ℂ) (f := fun t => pCharLine χ (onLine α t))
      (g := fun t => starRingEnd ℂ (pCharLine χ (onLine β t))) (pCharLine_memLp χ hα) hb
  simp_rw [pKernel_rank_sum]
  exact (memLp_finsetSum Finset.univ (fun χ _ => hi χ)).const_mul (2/(N.totient:ℂ))

private theorem pCharLine_pair {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℂ} (hg : MemLp g 2) :
    Integrable (fun t => starRingEnd ℂ (pCharLine χ (onLine σ t)) * g t) := by
  have hm := pCharLine_memLp χ hσ
  have hconj := hm.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (ae_of_all _ (fun t => (RCLike.norm_conj _).symm))
  exact hconj.integrable_mul hg

private def pGramSlot {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ t, starRingEnd ℂ (pCharLine χ (onLine σ t))* g t

private theorem pGram_line {N : ℕ} [NeZero N] (a : DirichletCharacter ℂ N → ℂ)
    {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℂ} (hg : MemLp g 2) :
    let f := fun t => (2/(N.totient : ℂ))*∑ χ, a χ*(starRingEnd ℂ (pCharLine χ (onLine σ t))*g t)
    Integrable f ∧ (∫ t, f t) = (2/(N.totient : ℂ))*∑ χ, a χ*pGramSlot χ σ g := by
  have hi (χ) := (pCharLine_pair χ hσ hg).const_mul (a χ)
  refine ⟨(integrable_finsetSum Finset.univ (fun χ _ => hi χ)).const_mul _,?_⟩
  simp only [integral_const_mul,integral_finsetSum Finset.univ (fun χ _ => hi χ), pGramSlot]

private theorem pGram_inner {N : ℕ} [NeZero N] (s : ℂ) {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℂ} (hg : MemLp g 2) :
    Integrable (fun t => Pkernel N s (onLine σ t) * g t) ∧
      (∫ t, Pkernel N s (onLine σ t)*g t) = (2/(N.totient : ℂ))*∑ χ : DirichletCharacter ℂ N, pCharLine χ s*pGramSlot χ σ g := by
  have he (t : ℝ) : Pkernel N s (onLine σ t)*g t =
      (2/(N.totient : ℂ))*∑ χ : DirichletCharacter ℂ N, pCharLine χ s*(starRingEnd ℂ (pCharLine χ (onLine σ t))*g t) := by
    rw [pKernel_rank_sum,mul_assoc,Finset.sum_mul]; simp only [mul_assoc]
  simp_rw [he]
  exact pGram_line _ hσ hg

/-- Finite-rank evaluation and all six integrability conclusions for arbitrary
square-integrable contour data on two positive lines. Only odd characters occur. -/
theorem Pkernel_quadraticForm_L2 {N : ℕ} [NeZero N] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ContourFun} (h1 : MemLp h.1 2) (h2 : MemLp h.2 2) :
    KernelIntegrable (Pkernel N) α β h ∧ TquadFormKernel (Pkernel N) α β h = PquadForm N α β (conjContour h) := by
  let J := fun χ : DirichletCharacter ℂ N => pGramSlot χ α h.1 + pGramSlot χ β h.2
  have hrow (s : ℂ) : TapplyKernel (Pkernel N) α β s h = (2/(N.totient : ℂ))*∑ χ : DirichletCharacter ℂ N, pCharLine χ s*J χ := by
    rw [TapplyKernel,(pGram_inner (N := N) s hα h1).2,(pGram_inner (N := N) s hβ h2).2,← mul_add,← Finset.sum_add_distrib]
    simp only [J,mul_add]
  have houter {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℂ} (hg : MemLp g 2) :
      let f := fun t => starRingEnd ℂ (TapplyKernel (Pkernel N) α β (onLine σ t) h)*g t
      Integrable f ∧ (∫ t, f t) = (2/(N.totient : ℂ))*∑ χ, starRingEnd ℂ (J χ)*pGramSlot χ σ g := by
    dsimp only
    have he (t : ℝ) : starRingEnd ℂ (TapplyKernel (Pkernel N) α β (onLine σ t) h)*g t =
        (2/(N.totient : ℂ))*∑ χ, starRingEnd ℂ (J χ)*(starRingEnd ℂ (pCharLine χ (onLine σ t))*g t) := by
      rw [hrow,map_mul,conj_two_div_totient,map_sum,mul_assoc,Finset.sum_mul]
      simp only [map_mul,mul_left_comm,mul_comm]
    simp_rw [he]
    exact pGram_line _ hσ hg
  refine ⟨⟨fun _ => (pGram_inner (N := N) _ hα h1).1,fun _ => (pGram_inner (N := N) _ hβ h2).1,
    fun _ => (pGram_inner (N := N) _ hα h1).1,fun _ => (pGram_inner (N := N) _ hβ h2).1,
    (houter hα h1).1,(houter hβ h2).1⟩,?_⟩
  rw [TquadFormKernel,(houter hα h1).2,(houter hβ h2).2,← mul_add,← Finset.sum_add_distrib]
  unfold PquadForm
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [← mul_add]
  change starRingEnd ℂ (J χ)*J χ = _
  by_cases hχ : χ.Odd
  · have he {σ : ℝ} (g : ℝ → ℂ) : pGramSlot χ σ g = PslotLineConj N χ σ g := by
      unfold pGramSlot PslotLineConj
      simp only [pCharLine,hχ,ite_true,map_div₀,map_add,map_one]
      simp_rw [div_mul_eq_mul_div]
    have hJ : J χ = starRingEnd ℂ (Pslot N α β (conjContour h) χ) := by
      simp only [J,he,Jchi_eq_conj,Pslot_conjContour]
    simp only [hχ,ite_true,hJ,starRingEnd_self_apply]
    exact RCLike.mul_conj _
  · simp [J,pGramSlot,pCharLine,hχ]

end BandCollapse
