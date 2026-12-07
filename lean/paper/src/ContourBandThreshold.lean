import ContourBandCompression
import KAppendixSharpness

/-! # Sharpness of the half-band cutoff for the complete residual operator -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap
namespace BandCollapse

private abbrev Line := Lp ℂ 2 (volume : Measure ℝ)

/-- A common smooth density determines a vector in the two-line Fourier band. -/
theorem appendixBand_fourier_representation {α β Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : AppendixBand α β Ξ Ψ h) :
    ∃ v : ContourHilbert, v ∈ contourFourierBand Ξ ∧
      ⇑v.ofLp.1 =ᵐ[volume] h.1 ∧ ⇑v.ofLp.2 =ᵐ[volume] h.2 := by
  have line (σ : ℝ) : ∃ f : Line, (∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 f : Line) x = 0) ∧
      ⇑f =ᵐ[volume] fun t => holBand Ψ (onLine σ t) := by
    let S : 𝓢(ℝ,ℂ) := (hasCompactSupport_holBandDensity B.compact σ).toSchwartzMap (contDiff_holBandDensity B.smooth σ)
    refine ⟨𝓕⁻ (S.toLp 2 : Line),?_,?_⟩
    · rw [FourierTransform.fourier_fourierInv_eq]
      filter_upwards [S.coeFn_toLp 2 volume] with x hx hbx
      rw [hx]
      change Ψ x * _ = 0
      rw [B.support x hbx,zero_mul]
    · rw [SchwartzMap.toLp_fourierInv_eq]
      refine ((𝓕⁻ S : 𝓢(ℝ,ℂ)).coeFn_toLp 2 volume).trans (ae_of_all _ fun x => ?_)
      rw [SchwartzMap.fourierInv_coe]
      exact (holBand_line_eq_fourierInv Ψ σ x).symm
  obtain ⟨f,hf,ef⟩ := line α
  obtain ⟨g,hg,eg⟩ := line β
  exact ⟨WithLp.toLp 2 (f,g),mem_contourFourierBand.mpr ⟨hf,hg⟩,B.lineα ▸ ef,B.lineβ ▸ eg⟩

/-- Below the first integer strictly greater than the half-modulus, the
arithmetic blocks still cancel, even for bandwidths slightly above N/2. -/
theorem residual_eq_K_before_next_integer {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hΞ : 0 ≤ Ξ)
    (hcut : Real.exp Ξ < (⌊(N:ℝ)/2⌋₊:ℝ)+1) {v : ContourHilbert} (hv : v ∈ contourFourierBand Ξ)
    {h : ContourFun} (e₁ : ⇑v.ofLp.1 =ᵐ[volume] h.1) (e₂ : ⇑v.ofLp.2 =ᵐ[volume] h.2) :
    TquadForm N (KNc N) α β h = KquadFormBlockC N α β h := by
  have hfloor : 2*⌊(N:ℝ)/2⌋₊ ≤ N := by
    exact_mod_cast (show 2*(⌊(N:ℝ)/2⌋₊:ℝ) ≤ N by linarith [Nat.floor_le (by positivity : 0 ≤ (N:ℝ)/2)])
  obtain ⟨fa,fb⟩ := mem_contourFourierBand.mp hv
  obtain ⟨hP,hD⟩ := PD_formulas_on_fourier_band (N := N) hα hβ hΞ hcut v.ofLp h e₁ e₂ fa fb
  have hPD := (hP.trans (quadForm_diagonal_closed (Nat.pos_of_ne_zero (NeZero.ne N)) hfloor _)).trans hD.symm
  rw [residual_form_eq_blocks_L2 hα hβ hα' hβ' ((memLp_congr_ae e₁).mp (Lp.memLp _))
    ((memLp_congr_ae e₂).mp (Lp.memLp _)),hPD,neg_add_cancel,zero_add]

/-- Above the half-band threshold, one smooth common profile already makes
the full residual form nonzero. The profile lies below the next integer
cutoff, where the arithmetic P and D blocks still cancel exactly. -/
theorem exists_nonzero_residual_above_half {N : ℕ} [NeZero N] {α β Ξ : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hw : (N:ℝ)/2 < Real.exp Ξ) :
    ∃ (Ψ : ℝ → ℂ) (h : ContourFun), AppendixBand α β Ξ Ψ h ∧ TquadForm N (KNc N) α β h ≠ 0 := by
  let M := ⌊(N:ℝ)/2⌋₊
  have next : (N:ℝ)/2 < (M:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨R,hR,hcap⟩ := exists_between (lt_min hw next)
  have hR₁ : 1 < R := by linarith [show (2:ℝ) ≤ N by exact_mod_cast hN]
  have hR₀ : 0 < R := zero_lt_one.trans hR₁
  let ξ := Real.log R
  have hexp : Real.exp ξ = R := Real.exp_log hR₀
  have hξ : ξ < Ξ := (Real.log_lt_iff_lt_exp hR₀).mpr (lt_min_iff.mp hcap).1
  obtain ⟨Ψ,h,B,hK⟩ := exists_nonzero_KquadFormBlockC_above_half hN hα hβ hα' hβ' hab
    (show (N:ℝ)/2 < Real.exp ξ by rwa [hexp])
  obtain ⟨v,hv,e₁,e₂⟩ := appendixBand_fourier_representation B
  have bw : bandRadius ξ ≤ bandRadius Ξ := div_le_div_of_nonneg_right hξ.le (by positivity)
  refine ⟨Ψ,h,⟨B.smooth,B.compact,B.nonnegXi.trans hξ.le,fun x hx => B.support x (bw.trans_lt hx),
    B.lineα,B.lineβ⟩,?_⟩
  rw [residual_eq_K_before_next_integer hα hβ hα' hβ' B.nonnegXi
    (by rw [hexp]; exact (lt_min_iff.mp hcap).2) hv e₁ e₂]
  exact hK

/-- On two distinct open-Beta lines the low-frequency compression of the
actual residual operator is zero exactly up to the inclusive cutoff N/2. -/
theorem residual_fourierBand_compression_eq_zero_iff {N : ℕ} [NeZero N] {α β Ξ : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) (hΞ : 0 ≤ Ξ) :
    (contourFourierBand Ξ).orthogonalProjectionOnto.comp
      ((residualContourOperator N hα hβ hα' hβ').comp (contourFourierBand Ξ).subtypeL) = 0 ↔
      Real.exp Ξ ≤ (N:ℝ)/2 := by
  refine ⟨fun hz => le_of_not_gt fun hw => ?_,residual_fourierBand_compression_eq_zero hα hβ hα' hβ' hΞ⟩
  obtain ⟨Ψ,h,B,hn⟩ := exists_nonzero_residual_above_half hN hα hβ hα' hβ' hab hw
  obtain ⟨v,hv,e₁,e₂⟩ := appendixBand_fourier_representation B
  let H := contourFourierBand Ξ
  let x : H := ⟨v,hv⟩
  let T := residualContourOperator N hα hβ hα' hβ'
  have he : H.orthogonalProjectionOnto (T v) = 0 := congrArg (fun A : H →L[ℂ] H => A x) hz
  have hi := H.inner_orthogonalProjectionOnto_eq_of_mem_right x (T v)
  rw [he,inner_zero_left] at hi
  exact hn ((residualContourOperator_matrix hα hβ hα' hβ' v v h h e₁ e₂ e₁ e₂).symm.trans hi.symm)

end BandCollapse
