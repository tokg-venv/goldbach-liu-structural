import ContourKernelHS

/-! # All six pointwise and outer K-block integrability conditions for L² data -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- One translated square-integrable function bounds every row of the
continued K kernel. This controls each base point, including individual
rows that a product-measure Hilbert–Schmidt bound cannot identify. -/
theorem exists_KkernelC_L2_row_majorant {N : ℕ} [NeZero N] {σ τ : ℝ}
    (hσ : 0<σ) (hτ : 0<τ) (hσ' : σ<1/2) (hτ' : τ<1/2) :
    ∃ F : ℝ → ℝ, MemLp F 2 ∧ ∀ t u : ℝ, ‖KkernelC N (onLine σ t) (onLine τ u)‖ ≤ F (t-u) := by
  let a := σ+τ
  have ha : 0<a := add_pos hσ hτ
  have ha' : a<1 := by dsimp [a]; linarith
  let Q := fun v : ℝ => (onLine a v - 1)⁻¹ - zetaFractInt (onLine a v)
  have residue : MemLp (fun v => (onLine a v - 1)⁻¹) 2 := by
    apply (memLp_lineKernel (sigma := -a) (by linarith) 1).congr_norm
    · exact (by unfold onLine; fun_prop : Measurable (fun v => (onLine a v - 1)⁻¹)).aestronglyMeasurable
    · filter_upwards with v
      rw [norm_lineKernel,show onLine a v - 1 = -starRingEnd ℂ ((1 + (-a : ℝ) : ℂ) + v*Complex.I) by
        simp [onLine]; ring]
      rw [norm_inv,norm_inv,norm_neg,RCLike.norm_conj]
  have hQ : MemLp Q 2 := residue.sub (memLp_zetaFractInt_onLine ha)
  obtain ⟨P,hP,hprod⟩ := norm_PNprod_le N ha
  obtain ⟨K,hK,hgamma⟩ := norm_KminusG_uniform_two hσ hτ hσ' hτ'
  let C := (N:ℝ)^(-a) * ‖(singularSeries N : ℂ)‖ * P * K
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨fun v => (4*C)*‖Q v‖,hQ.norm.const_mul _,fun t u => ?_⟩
  let s := onLine σ t
  let z := starRingEnd ℂ (onLine τ u)
  let w := s+z
  have hw : w = onLine a (t-u) := by
    apply Complex.ext <;> simp [w,s,z,onLine,a]
    ring
  have hre : w.re = a := by simp [hw,onLine]
  have ne : w≠1 := fun h => ha'.ne (by simpa [h] using hre.symm)
  have hzeta : riemannZeta w = w * Q (t-u) := by
    rw [riemannZeta_eq_zetaEM (hre ▸ ha) ne]
    simp only [zetaEM,Q,← hw,mul_sub,div_eq_mul_inv]
  have nN : ‖(N:ℂ)^(-w)‖ = (N:ℝ)^(-a) := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by norm_num,Complex.norm_cpow_eq_rpow_re_of_pos hN]
    simp [hre]
  have nK : ‖KminusG s z‖ ≤ K := by simpa [s,z,onLine] using hgamma t (-u)
  have nP := hprod w hre.ge
  have hs₁ : 1 ≤ ‖1+s‖ := by simpa [s,onLine,add_assoc] using one_le_norm_one_add hσ.le t
  have hz₁ : 1 ≤ ‖1+z‖ := one_le_norm_one_add_conj hτ.le u
  have add_bound (y : ℂ) (H : 1 ≤ ‖1+y‖) : ‖y‖ ≤ 2*‖1+y‖ := by
    have hy := norm_sub_le (1+y) 1
    rw [add_sub_cancel_left,norm_one] at hy
    linarith
  have scale : ‖w‖ ≤ 4*(‖1+s‖*‖1+z‖) := by
    have h₁ := mul_le_mul_of_nonneg_left hz₁ (norm_nonneg (1+s))
    have h₂ := mul_le_mul_of_nonneg_right hs₁ (norm_nonneg (1+z))
    nlinarith [norm_add_le s z,add_bound s hs₁,add_bound z hz₁,show w=s+z by rfl]
  have den : 0 < ‖1+s‖*‖1+z‖ := mul_pos (by linarith) (by linarith)
  change ‖-((N:ℂ)^(-w)*((singularSeries N:ℂ)*riemannZeta w*PNprod N w)*KminusG s z) /
    ((1+s)*(1+z))‖ ≤ _
  rw [hzeta,norm_div,norm_neg]
  simp only [norm_mul,nN]
  apply (div_le_iff₀ den).mpr
  calc
    _ = ((N:ℝ)^(-a)*‖(singularSeries N:ℂ)‖*‖PNprod N w‖*‖KminusG s z‖)*‖w‖*‖Q (t-u)‖ := by ring
    _ ≤ C * (4*(‖1+s‖*‖1+z‖)) * ‖Q (t-u)‖ := by dsimp only [C]; gcongr
    _ = _ := by ring

private theorem memLp_row_of_majorant {k : ℝ × ℝ → ℂ} {F : ℝ → ℝ}
    (hc : Continuous k) (hf : MemLp F 2 (volume : Measure ℝ)) (H : ∀ t u, ‖k (t,u)‖ ≤ F (t-u))
    (t : ℝ) : MemLp (fun u : ℝ => k (t,u)) 2 (volume : Measure ℝ) := by
  have mp : MeasurePreserving (fun u : ℝ => t-u) volume volume := volume.measurePreserving_sub_left t
  have hm : Continuous (fun u : ℝ => k (t,u)) := hc.comp (continuous_const.prodMk continuous_id)
  exact (hf.comp_measurePreserving mp).mono' hm.aestronglyMeasurable (ae_of_all _ (H t))

/-- Every row is square-integrable. The row functions are defined on all
of the real line with the actual pointwise values of the analytic kernel. -/
theorem memLp_KkernelC_row {N : ℕ} [NeZero N] {σ τ : ℝ} (hσ : 0<σ) (hτ : 0<τ)
    (hσ' : σ<1/2) (hτ' : τ<1/2) (t : ℝ) :
    MemLp (fun u => KkernelC N (onLine σ t) (onLine τ u)) 2 := by
  obtain ⟨F,hF,bound⟩ := exists_KkernelC_L2_row_majorant (N := N) hσ hτ hσ' hτ'
  exact memLp_row_of_majorant (k := fun p => KkernelC N (onLine σ p.1) (onLine τ p.2))
    (continuous_KkernelC_onLines hσ hτ hσ' hτ') hF bound t

private theorem kernelIntegrable_of_L2_rows {k : ℂ → ℂ → ℂ} {P : ℝ → Prop} {α β : ℝ} {h : ContourFun}
    (hα : P α) (hβ : P β)
    (row : ∀ {a b}, P a → P b → ∀ t : ℝ, MemLp (fun u : ℝ => k (onLine a t) (onLine b u)) 2)
    (plane : ∀ {a b}, P a → P b → MemLp (fun p : ℝ × ℝ => k (onLine a p.1) (onLine b p.2)) 2 (volume.prod volume))
    (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) : KernelIntegrable k α β h := by
  have rows {a b : ℝ} (ha : P a) (hb : P b) {g : ℝ → ℂ} (hg : MemLp g 2) (t : ℝ) :
      Integrable (fun u => k (onLine a t) (onLine b u) * g u) := by
    have H := (row ha hb t).integrable_mul hg
    simpa only [Pi.mul_def] using H
  have outer {a : ℝ} (ha : P a) {f : ℝ → ℂ} (hf : MemLp f 2) :
      Integrable (fun t => starRingEnd ℂ (TapplyKernel k α β (onLine a t) h) * f t) := by
    have one {b : ℝ} (hb : P b) {g : ℝ → ℂ} (hg : MemLp g 2) :
        Integrable (fun t => starRingEnd ℂ (∫ u, k (onLine a t) (onLine b u) * g u) * f t) := by
      obtain ⟨_,spec⟩ := exists_line_kernel_operator (plane ha hb)
      exact (spec (hf.toLp _) (hg.toLp _) hf.coeFn_toLp hg.coeFn_toLp).1
    simpa only [TapplyKernel,map_add,add_mul,Pi.add_def] using (one hα h₁).add (one hβ h₂)
  exact ⟨rows hα hα h₁,rows hα hβ h₂,rows hβ hα h₁,rows hβ hβ h₂,outer hα h₁,outer hβ h₂⟩

/-- The original six-component proposition holds on arbitrary L² representatives.
The four inner integrability conditions hold at every real base point.
The two outer conditions follow from the Hilbert–Schmidt bound. -/
theorem kernelIntegrable_KkernelC_L2 {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (hα : 0<α) (hβ : 0<β) (hα' : α<1/2) (hβ' : β<1/2)
    (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) : KernelIntegrable (KkernelC N) α β h :=
  kernelIntegrable_of_L2_rows (P := fun x => 0<x ∧ x<1/2) ⟨hα,hα'⟩ ⟨hβ,hβ'⟩
    (fun ha hb => memLp_KkernelC_row ha.1 hb.1 ha.2 hb.2)
    (fun ha hb => memLp_KkernelC_two ha.1 hb.1 ha.2 hb.2) h₁ h₂

/-- The diagonal block also satisfies all six conditions for L² data, on
any two positive contour lines. -/
theorem kernelIntegrable_DkernelC_L2 {N : ℕ} {α β : ℝ} {h : ContourFun}
    (hα : 0<α) (hβ : 0<β) (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) :
    KernelIntegrable (DkernelC N) α β h := by
  apply kernelIntegrable_of_L2_rows (P := fun x => 0<x) hα hβ _ (fun ha hb => memLp_DkernelC_two ha hb) h₁ h₂
  intro a b ha hb t
  let s := onLine a t
  let w := fun u : ℝ => s + starRingEnd ℂ (onLine b u)
  have hw (u : ℝ) : (w u).re = a+b := by simp [w,s,onLine]
  have hdn : Continuous (fun u => DN N (w u)) :=
    (continuousOn_DN N).comp_continuous (by unfold w onLine; fun_prop) (fun u => by
      change 0 < (w u).re; rw [hw]; exact add_pos ha hb)
  have hn (u : ℝ) : 1+starRingEnd ℂ (onLine b u) ≠ 0 := by
    rw [← map_one (starRingEnd ℂ),← map_add,map_ne_zero]
    exact one_add_onLine_ne hb.le u
  have hc : Continuous (fun u : ℝ => DkernelC N s (onLine b u)) :=
    hdn.neg.div (by unfold onLine; fun_prop) (fun u => mul_ne_zero (one_add_onLine_ne ha.le t) (hn u))
  have invnorm : MemLp (fun u : ℝ => ‖(1+onLine b u)⁻¹‖) 2 := by
    simpa [norm_lineKernel,onLine,add_assoc] using (memLp_lineKernel (sigma := b) (by linarith) 1).norm
  apply (invnorm.const_mul (DNmajorant N (a+b)/‖1+s‖)).mono' hc.aestronglyMeasurable
  filter_upwards with u
  have hu := norm_DN_le (N := N) (σ := (a+b)/2) (w := w u) (by linarith) (by rw [hw]; ring)
  rw [show 2*((a+b)/2) = a+b by ring] at hu
  have eqnorm : ‖1+starRingEnd ℂ (onLine b u)‖ = ‖1+onLine b u‖ := by
    rw [← map_one (starRingEnd ℂ),← map_add,RCLike.norm_conj,map_one]
  simp only [DkernelC,norm_neg,norm_mul,eqnorm,norm_inv,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ‖DN N (w u)‖ * ((‖1+s‖)⁻¹ * (‖1+onLine b u‖)⁻¹) := by dsimp only [w]; ring
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- All three continued contour blocks meet their original integrability
packages for any pair of square-integrable boundary representatives. -/
theorem residual_blocks_integrable_L2 {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (hα : 0<α) (hβ : 0<β) (hα' : α<1/2) (hβ' : β<1/2)
    (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) :
    KernelIntegrable (Pkernel N) α β h ∧ KernelIntegrable (DkernelC N) α β h ∧
      KernelIntegrable (KkernelC N) α β h :=
  ⟨(Pkernel_quadraticForm_L2 hα hβ h₁ h₂).1,kernelIntegrable_DkernelC_L2 hα hβ h₁ h₂,
    kernelIntegrable_KkernelC_L2 hα hβ hα' hβ' h₁ h₂⟩

end BandCollapse
