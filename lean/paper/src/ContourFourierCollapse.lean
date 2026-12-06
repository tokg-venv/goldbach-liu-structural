import PDFourierBand
import KIndependentLines

/-! # Theorem 3.2 and Corollary 3.3 on the full band-limited contour space -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace BandCollapse

/-- Theorem 3.2 for two independent L² contour components. The frequency
cutoff includes the endpoint, and the quadratic form accepts any representatives. -/
theorem KquadFormBlockC_vanishes_on_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ ≤ (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    KquadFormBlockC N α β h = 0 := by
  obtain ⟨Q,hQ,rep⟩ := exists_continuous_KquadFormBlockC_L2 (N := N) hα hβ hα' hβ'
  rw [← rep v h h1 h2]
  apply contour_fourier_band_induction (α := α) (β := β) (Z := {z | Q z = 0})
    (isClosed_eq hQ continuous_const) _ v ha hb
  intro z Φ Ψ hΦ hΨ sΦ sΨ eΦ eΨ
  exact (rep z (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t)) eΦ eΨ).trans
    (Kkernel_vanishes_of_densities hα hβ hα' hβ' hab hΞ hband hΦ hΨ sΦ sΨ)

/-- Corollary 3.3. The complete continued residual form on the two-line
contour vanishes for every pair of L² inputs supported in the Fourier band. -/
theorem T_Nc_vanishes_on_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ < (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    TquadForm N (KNc N) α β h = 0 := by
  obtain ⟨Q,hQ,rep⟩ := exists_continuous_kernelForm_L2 (kernel N (KNc N))
    (memLp_residualKernel_two hα hα hα' hα') (memLp_residualKernel_two hα hβ hα' hβ')
    (memLp_residualKernel_two hβ hα hβ' hα') (memLp_residualKernel_two hβ hβ hβ' hβ')
  apply (rep v h h1 h2).symm.trans
  apply contour_fourier_band_induction (α := α) (β := β) (Z := {z | Q z = 0})
    (isClosed_eq hQ continuous_const) _ v ha hb
  intro z Φ Ψ hΦ hΨ sΦ sΨ eΦ eΨ
  let g : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
  apply (rep z g eΦ eΨ).trans
  obtain ⟨hiP,hiD,hPD⟩ := PD_cancel_of_densities (N := N) hα hβ hΞ hband hΦ hΨ sΦ sΨ
  have line {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : ∀ x, bandRadius Ξ < |x| → f x = 0)
      (σ : ℝ) : Measurable (fun t => holBand f (onLine σ t)) ∧ Integrable (fun t => holBand f (onLine σ t)) := by
    have hc := HasCompactSupport.intro (f := f) (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
      isCompact_Icc (fun t ht => hs t (lt_of_not_ge fun h => ht (abs_le.mp h)))
    exact ⟨(((show Differentiable ℂ (holBand f) from holBand_differentiableAt hc hf).continuous).comp
      (by unfold onLine; fun_prop)).measurable, holBand_integrable_line hc hf σ⟩
  obtain ⟨hm1,hi1⟩ := line hΦ sΦ α
  obtain ⟨hm2,hi2⟩ := line hΨ sΨ β
  have hiK := kernelIntegrable_KkernelC_of_integrable (N := N) (h := g) hα hβ hα' hβ' hm1 hm2 hi1 hi2
  have he := hadd_holds_of_model (KNc N) hiP hiD hiK
  change TquadForm N (KNc N) α β g = _
  change TquadForm N (KNc N) α β g = TquadFormKernel (Pkernel N) α β g + DquadForm N α β g + KquadFormBlockC N α β g at he
  exact he.trans (by rw [show TquadFormKernel (Pkernel N) α β g + DquadForm N α β g = 0 from hPD,
    show KquadFormBlockC N α β g = 0 from Kkernel_vanishes_of_densities hα hβ hα' hβ' hab hΞ hband.le hΦ hΨ sΦ sΨ,zero_add])

end BandCollapse
