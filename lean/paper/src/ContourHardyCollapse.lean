import ContourKernelHS
import PDContourAssembly
import KAppendixHardyExtension

/-! # The complete residual quadratic form on Hardy traces -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- Corollary 3.3 for the entire band-limited Hardy trace class of the Appendix.
The input is a single square-integrable frequency profile, with arbitrary
representative and no quantitative regularity or decay assumptions. -/
theorem T_Nc_vanishes_on_Hardy_band {N : ℕ} [NeZero N] {Ξ α β : ℝ} {φ : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hφ : MemLp φ 2) (hs : ∀ᵐ x ∂volume, Ξ < |x| → φ x = 0)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hband : Real.exp Ξ < (N:ℝ)/2) :
    TquadForm N (KNc N) α β (appendixContour α β φ) = 0 := by
  let V := fun f : Lp ℂ 2 (volume : Measure ℝ) => (bandLineL2 Ξ α f,bandLineL2 Ξ β f)
  obtain ⟨Q,hQ,hrep⟩ := exists_continuous_kernelForm_L2 (kernel N (KNc N))
    (memLp_residualKernel_two hα hα hα' hα') (memLp_residualKernel_two hα hβ hα' hβ')
    (memLp_residualKernel_two hβ hα hβ' hα') (memLp_residualKernel_two hβ hβ hβ' hβ')
  have hval {f : Lp ℂ 2 (volume : Measure ℝ)} {g : ℝ → ℂ} (he : ⇑f =ᵐ[volume] g)
      (hg : ∀ᵐ x ∂volume, Ξ < |x| → g x = 0) :
      Q (V f) = TquadForm N (KNc N) α β (appendixContour α β g) :=
    hrep _ _ (bandLineL2_ae f he hg) (bandLineL2_ae f he hg)
  have hclosed : IsClosed {f | Q (V f) = 0} :=
    isClosed_eq (hQ.comp ((bandLineL2 Ξ α).continuous.prodMk (bandLineL2 Ξ β).continuous)) continuous_const
  have hd : closure {f : Lp ℂ 2 (volume : Measure ℝ) | ∃ g : ℝ → ℂ, AppendixProfile Ξ g ∧ f =ᵐ[volume] g}
      ⊆ {f | Q (V f) = 0} := by
    apply closure_minimal _ hclosed
    rintro f ⟨g,hg,he⟩
    exact (hval he (ae_of_all _ hg.support)).trans (T_Nc_vanishes_on_appendixBand
      (appendixBand_of_angularProfile hΞ hg α β) hα hβ hα' hβ' hab hband)
  have hfs : ∀ᵐ x ∂volume, Ξ < |x| → hφ.toLp φ x = 0 := by
    filter_upwards [hφ.coeFn_toLp,hs] with x he hz using fun h => he.trans (hz h)
  exact (hval hφ.coeFn_toLp hs).symm.trans (hd (mem_closure_smoothProfiles _ hfs))

end BandCollapse
