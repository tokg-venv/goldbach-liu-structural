import ContourKernelHS

/-! # Hilbert–Schmidt contour forms on two possibly coincident lines -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private abbrev HSLine (k : ℂ → ℂ → ℂ) (a b : ℝ) :=
  MemLp (fun p : ℝ × ℝ => k (onLine a p.1) (onLine b p.2)) 2 (volume.prod volume)

private def slotIntegrand (k : ℂ → ℂ → ℂ) (a b : ℝ) (f g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  starRingEnd ℂ (k (onLine a p.1) (onLine b p.2) * g p.2) * f p.1

private def slot (k : ℂ → ℂ → ℂ) (a b : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ p, slotIntegrand k a b f g p ∂volume.prod volume

private theorem slot_integrable {k : ℂ → ℂ → ℂ} {a b : ℝ} {f g : ℝ → ℂ}
    (hk : HSLine k a b) (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (slotIntegrand k a b f g) (volume.prod volume) := by
  have conjLp {X : Type} [MeasurableSpace X] {μ : Measure X} {v : X → ℂ} (hv : MemLp v 2 μ) :
      MemLp (fun x => starRingEnd ℂ (v x)) 2 μ :=
    hv.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ fun x => (RCLike.norm_conj _).symm)
  have hi := (conjLp hk).integrable_mul (memLp_two_mul_prod hf (conjLp hg))
  apply hi.congr (ae_of_all _ fun p => ?_)
  simp only [Pi.mul_apply,slotIntegrand,map_mul]
  ring

private theorem slot_iterated (k : ℂ → ℂ → ℂ) (a b : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    (∫ u, slotIntegrand k a b f g (t,u)) =
      starRingEnd ℂ (∫ u, k (onLine a t) (onLine b u) * g u) * f t := by
  simp only [slotIntegrand,integral_mul_const,integral_conj]

private theorem form_slots {k : ℂ → ℂ → ℂ} {a b : ℝ} {h : ContourFun}
    (haa : HSLine k a a) (hab : HSLine k a b) (hba : HSLine k b a) (hbb : HSLine k b b)
    (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) :
    TquadFormKernel k a b h =
      (slot k a a h.1 h.1 + slot k a b h.1 h.2) +
      (slot k b a h.2 h.1 + slot k b b h.2 h.2) := by
  have row {x : ℝ} {f : ℝ → ℂ} (hx : HSLine k x a) (hy : HSLine k x b) (hf : MemLp f 2) :
      (∫ t, starRingEnd ℂ (TapplyKernel k a b (onLine x t) h) * f t) =
        slot k x a f h.1 + slot k x b f h.2 := by
    have hA := slot_integrable hx hf h₁
    have hB := slot_integrable hy hf h₂
    simp only [TapplyKernel,map_add,add_mul,slot,integral_prod _ hA,integral_prod _ hB,← slot_iterated]
    exact integral_add hA.integral_prod_left hB.integral_prod_left
  exact congrArg₂ (·+·) (row haa hab h₁) (row hba hbb h₂)

/-- The residual form splits on all square-integrable contour representatives. -/
theorem residual_form_eq_blocks_L2 {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) :
    TquadForm N (KNc N) α β h = TquadFormKernel (Pkernel N) α β h +
      DquadForm N α β h + KquadFormBlockC N α β h := by
  have split {a b : ℝ} {f g : ℝ → ℂ} (ha : 0<a) (hb : 0<b) (ha' : a<1/2) (hb' : b<1/2)
      (hf : MemLp f 2) (hg : MemLp g 2) :
      slot (kernel N (KNc N)) a b f g = slot (Pkernel N) a b f g +
        slot (DkernelC N) a b f g + slot (KkernelC N) a b f g := by
    have hP := slot_integrable (memLp_Pkernel_two (N := N) ha hb) hf hg
    have hD := slot_integrable (memLp_DkernelC_two (N := N) ha hb) hf hg
    have hK := slot_integrable (memLp_KkernelC_two (N := N) ha hb ha' hb') hf hg
    have he (s z : ℂ) : kernel N (KNc N) s z = Pkernel N s z + DkernelC N s z + KkernelC N s z := by
      unfold Pkernel DkernelC KkernelC kernel
      ring
    have hi (p : ℝ × ℝ) : slotIntegrand (kernel N (KNc N)) a b f g p =
        (slotIntegrand (Pkernel N) a b f g p + slotIntegrand (DkernelC N) a b f g p) +
        slotIntegrand (KkernelC N) a b f g p := by simp only [slotIntegrand,he,add_mul,map_add]
    simp only [slot,hi]
    simpa only [Pi.add_apply] using ((integral_add (hP.add hD) hK).trans
      (congrArg₂ (·+·) (integral_add hP hD) rfl))
  rw [TquadForm_eq_kernel,DquadForm_eq_kernel,KquadFormBlockC,
    form_slots (memLp_residualKernel_two hα hα hα' hα') (memLp_residualKernel_two hα hβ hα' hβ')
      (memLp_residualKernel_two hβ hα hβ' hα') (memLp_residualKernel_two hβ hβ hβ' hβ') h₁ h₂,
    form_slots (memLp_Pkernel_two hα hα) (memLp_Pkernel_two hα hβ)
      (memLp_Pkernel_two hβ hα) (memLp_Pkernel_two hβ hβ) h₁ h₂,
    form_slots (memLp_DkernelC_two hα hα) (memLp_DkernelC_two hα hβ)
      (memLp_DkernelC_two hβ hα) (memLp_DkernelC_two hβ hβ) h₁ h₂,
    form_slots (memLp_KkernelC_two hα hα hα' hα') (memLp_KkernelC_two hα hβ hα' hβ')
      (memLp_KkernelC_two hβ hα hβ' hα') (memLp_KkernelC_two hβ hβ hβ' hβ') h₁ h₂,
    split hα hα hα' hα' h₁ h₁,split hα hβ hα' hβ' h₁ h₂,
    split hβ hα hβ' hα' h₂ h₁,split hβ hβ hβ' hβ' h₂ h₂]
  ring

/-- On a repeated line the two boundary representatives add. The second
component of the equivalent contour pair is zero on any auxiliary line. -/
theorem TquadFormKernel_coincident {k : ℂ → ℂ → ℂ} {a : ℝ} (b : ℝ) {h : ContourFun}
    (hk : MemLp (fun p : ℝ × ℝ => k (onLine a p.1) (onLine a p.2)) 2 (volume.prod volume))
    (h₁ : MemLp h.1 2) (h₂ : MemLp h.2 2) :
    TquadFormKernel k a a h = TquadFormKernel k a b (h.1+h.2,0) := by
  rw [form_slots hk hk hk hk h₁ h₂]
  have hsum := slot_integrable hk (h₁.add h₂) (h₁.add h₂)
  have er : TquadFormKernel k a b (h.1+h.2,0) = slot k a a (h.1+h.2) (h.1+h.2) := by
    rw [slot,integral_prod _ hsum]
    simp only [slot_iterated,TquadFormKernel,TapplyKernel,Pi.zero_apply,mul_zero,integral_zero,add_zero]
  rw [er]
  have aa := slot_integrable hk h₁ h₁
  have ab := slot_integrable hk h₁ h₂
  have ba := slot_integrable hk h₂ h₁
  have bb := slot_integrable hk h₂ h₂
  have he (p : ℝ × ℝ) : slotIntegrand k a a (h.1+h.2) (h.1+h.2) p =
      (slotIntegrand k a a h.1 h.1 p + slotIntegrand k a a h.1 h.2 p) +
      (slotIntegrand k a a h.2 h.1 p + slotIntegrand k a a h.2 h.2 p) := by
    simp only [slotIntegrand,Pi.add_apply,mul_add,map_add,add_mul]
  simp only [slot,he]
  simpa only [Pi.add_apply] using ((integral_add (aa.add ab) (ba.add bb)).trans
    (congrArg₂ (·+·) (integral_add aa ab) (integral_add ba bb))).symm

end BandCollapse
