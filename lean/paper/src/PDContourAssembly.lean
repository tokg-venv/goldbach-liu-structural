import PBandSlots
import PFiniteRank
import KAppendixVanishing

/-! # Band collapse for the continued residual kernel on smooth contour data -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform SchwartzMap
namespace BandCollapse

private theorem density_line_data {Ψ : ℝ → ℂ} {Ξ : ℝ} (hΞ : 0 ≤ Ξ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) (σ : ℝ) :
    let g := fun t => holBand Ψ (onLine σ t)
    Continuous g ∧ Integrable g ∧ MemLp g 2 ∧ FourierSupported Ξ g ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖g t‖ ≤ C/(1+|t|)^2 := by
  have hc := HasCompactSupport.intro (f := Ψ) (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
    isCompact_Icc (fun t ht => hb t (lt_of_not_ge fun h => ht (abs_le.mp h)))
  let F : 𝓢(ℝ, ℂ) := (hasCompactSupport_holBandDensity hc σ).toSchwartzMap (contDiff_holBandDensity hs σ)
  have he : (fun t => holBand Ψ (onLine σ t)) = ⇑(𝓕⁻ F : 𝓢(ℝ,ℂ)) := by
    funext t; rw [SchwartzMap.fourierInv_coe]; exact holBand_line_eq_fourierInv Ψ σ t
  refine ⟨he ▸ (𝓕⁻ F : 𝓢(ℝ,ℂ)).continuous,holBand_integrable_line hc hs σ,he ▸ (𝓕⁻ F : 𝓢(ℝ,ℂ)).memLp 2,
    holBand_fourierSupported_line hc hs hΞ hb σ,?_⟩
  obtain ⟨C,hC,H⟩ := holBand_strip_decay (a := σ) (b := σ) 2 hc hs
  exact ⟨C,hC,fun t => (le_div_iff₀ (by positivity)).mpr (by simpa only [onLine,mul_comm] using H σ ⟨le_rfl,le_rfl⟩ t)⟩

/-- Both kernel forms evaluated on smooth independent band-limited densities.
The frequency cutoff works also above N/2, where the P form need not be diagonal. -/
theorem PD_formulas_of_densities {N M : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hcut : Real.exp Ξ < (M:ℝ)+1)
    {Φ Ψ : ℝ → ℂ} (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΦb : ∀ x, bandRadius Ξ < |x| → Φ x = 0) (hΨb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
    let H := HcontourAt (conjContour h) α β
    KernelIntegrable (Pkernel N) α β h ∧ KernelIntegrable (DkernelC N) α β h ∧
      TquadFormKernel (Pkernel N) α β h = quadForm M H (charFactorNat N) ∧
      -DquadForm N α β h = ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n N),
        (ArithmeticFunction.vonMangoldt n : ℂ)^2 / (n:ℂ) * H n * starRingEnd ℂ (H n) := by
  let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
  obtain ⟨hc1,hi1,hl1,hb1,A,hA,hA'⟩ := density_line_data hΞ hΦs hΦb α
  obtain ⟨hc2,hi2,hl2,hb2,B,hB,hB'⟩ := density_line_data hΞ hΨs hΨb β
  have ha1 : -1 < α := by linarith
  have hb2' : -1 < β := by linarith
  have hz (n : ℕ) (hn : M < n) : KcontourAt h α β n = 0 := KcontourAt_eq_zero_of_band
    (h := h) ha1 hb2' hi1 hi2 hb1 hb2 (hcut.trans_le (by exact_mod_cast Nat.succ_le_of_lt hn))
  let K := ∑ n ∈ Finset.range (M+1), ‖KcontourAt h α β n‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKb (n : ℕ) : ‖KcontourAt h α β n‖ ≤ K := by
    by_cases hn : n ≤ M
    · exact Finset.single_le_sum (fun k _ => norm_nonneg (KcontourAt h α β k)) (Finset.mem_range.mpr (by omega : n < M+1))
    · simpa [hz n (lt_of_not_ge hn)] using hK
  let C := max A B
  have hC := hA.trans (le_max_left A B)
  have hd1 (t : ℝ) : ‖h.1 t‖ ≤ C/(1+|t|)^2 := (hA' t).trans (by gcongr; exact le_max_left _ _)
  have hd2 (t : ℝ) : ‖h.2 t‖ ≤ C/(1+|t|)^2 := (hB' t).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨hIntP,hP⟩ := Pkernel_quadraticForm_L2 (N := N) (h := h) hα hβ hl1 hl2
  refine ⟨hIntP,kernelIntegrable_DkernelC_of_lines (h := h) hα hβ hC hc1 hc2 hd1 hd2 hKb,
    hP.trans (PquadForm_conj_eq_quadForm_of_densities hα hβ hΞ hcut hΦs hΨs hΦb hΨb),?_⟩
  have hD := hD_of_band (N := N) hα hβ ha1 hb2' hC hK hc1 hc2 hd1 hd2 hKb hz
  have he (n : ℕ) : KcontourAt h α β n = starRingEnd ℂ (HcontourAt (conjContour h) α β n) := by
    simp only [KcontourAt,KAt,HcontourAt,conjContour,map_add]
  apply hD.trans
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [he,starRingEnd_self_apply]
  ring

/-- The P and D kernels cancel for smooth band-limited data on two positive
lines. The lines can be chosen independently and their complex densities can differ. -/
theorem PD_cancel_of_densities {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ < (N:ℝ)/2)
    {Φ Ψ : ℝ → ℂ} (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΦb : ∀ x, bandRadius Ξ < |x| → Φ x = 0) (hΨb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
    KernelIntegrable (Pkernel N) α β h ∧ KernelIntegrable (DkernelC N) α β h ∧
      TquadFormKernel (Pkernel N) α β h + DquadForm N α β h = 0 := by
  let M := ⌊Real.exp Ξ⌋₊
  have hMN : 2*M < N := by
    have hr : 2*(M:ℝ) < N := by linarith [Nat.floor_le (Real.exp_pos Ξ).le]
    exact_mod_cast hr
  obtain ⟨hiP,hiD,hP,hD⟩ := PD_formulas_of_densities (N := N) hα hβ hΞ (Nat.lt_floor_add_one _) hΦs hΨs hΦb hΨb
  exact ⟨hiP,hiD,eq_neg_iff_add_eq_zero.mp ((hP.trans (quadForm_diagonal (Nat.pos_of_ne_zero (NeZero.ne N)) hMN _)).trans hD.symm)⟩

/-- The continued residual kernel vanishes on the smooth Hardy trace class
below N/2. The only analytic domain conditions are on the contour lines,
the frequency support and the common smooth density. -/
theorem T_Nc_vanishes_on_appendixBand {N : ℕ} [NeZero N] {α β Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (B : AppendixBand α β Ξ Ψ h) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (hab : α ≠ β) (hband : Real.exp Ξ < (N:ℝ)/2) : TquadForm N (KNc N) α β h = 0 := by
  obtain ⟨hP,hD,hPD⟩ := PD_cancel_of_densities hα hβ B.nonnegXi hband B.smooth B.smooth B.support B.support
  have he : (fun t => holBand Ψ (onLine α t), fun t => holBand Ψ (onLine β t)) = h :=
    Prod.ext B.lineα.symm B.lineβ.symm
  rw [he] at hP hD hPD
  have h1 : Integrable h.1 := B.lineα ▸ holBand_integrable_line B.compact B.smooth α
  have h2 : Integrable h.2 := B.lineβ ▸ holBand_integrable_line B.compact B.smooth β
  have hK := kernelIntegrable_KkernelC_of_integrable (N := N) hα hβ hα' hβ'
    (appendixBand_continuous_line1 B).measurable (appendixBand_continuous_line2 B).measurable h1 h2
  have heq := hadd_holds_of_model (KNc N) hP hD hK
  change TquadForm N (KNc N) α β h = TquadFormKernel (Pkernel N) α β h + DquadForm N α β h + KquadFormBlockC N α β h at heq
  rw [heq,hPD,KquadFormBlockC_vanishes_at_half B hα hβ hα' hβ' hab hband.le,zero_add]

end BandCollapse
