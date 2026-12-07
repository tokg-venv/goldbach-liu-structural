import ContourFourierCollapse
import ContourSlotIntegral

/-! # The diagonal and residual contour formulas at the closed half-band threshold -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace BandCollapse

/-- A possible collision with the negative congruence class at the endpoint
forces both indices to equal half the modulus. Such an index is either
non-coprime to the modulus or equal to one, where the von Mangoldt weight vanishes. -/
theorem quadForm_diagonal_closed {N M : ℕ} (hN : 0 < N) (hM : 2*M ≤ N) (H : ℕ → ℂ) :
    quadForm M H (charFactorNat N) =
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
        (ArithmeticFunction.vonMangoldt m : ℂ)^2 / (m:ℂ) * H m * starRingEnd ℂ (H m) := by
  have off (m : ℕ) (hm : m ∈ Finset.Icc 1 M) (n : ℕ) (hn : n ∈ Finset.Icc 1 M)
      (hne : m ≠ n) : charFactorNat N m n = 0 := by
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hlt : m+n < N := by omega
    have hmod : ¬ n ≡ m [MOD N] := fun he =>
      hne (Nat.ModEq.eq_of_lt_of_lt he (by omega) (by omega)).symm
    simp [charFactorNat,hmod,Nat.mod_eq_of_lt hlt,show m ≠ 0 by omega]
  rw [quadForm_collapse H _ off,Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
  rw [lambdaWeight_self hm₁]
  by_cases hc : m.Coprime N
  · rw [ite_eq_left hc]
    rcases lt_or_eq_of_le (show 2*m ≤ N by omega) with hlt | he
    · rw [charFactorNat_self hN hm₁ hlt hc,mul_one]
    · have hm1 : m = 1 := by
        by_contra hn
        exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < m) (dvd_refl m) (he ▸ dvd_mul_left m 2) hc
      simp [hm1]
  · have hn : ¬(m*m).Coprime N := fun h => hc (h.coprime_dvd_left (dvd_mul_right m m))
    simp [hc,charFactorNat,hn]

/-- Theorem 3.1 with the full arithmetic sum, including equality in the half-band cutoff. -/
theorem PD_diagonal_tsum_on_closed_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ ≤ (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    let H := fun n => Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n v
    TquadFormKernel (Pkernel N) α β h = -DquadForm N α β h ∧ -DquadForm N α β h =
      ∑' n : ℕ, if Nat.Coprime n N then (ArithmeticFunction.vonMangoldt n : ℂ)^2 / (n:ℂ) *
        H n * starRingEnd ℂ (H n) else 0 := by
  obtain ⟨hP,hD⟩ := PD_formulas_on_fourier_band (N := N) hα hβ hΞ
    (Nat.lt_floor_add_one _) v h h1 h2 ha hb
  have hM : 2*⌊Real.exp Ξ⌋₊ ≤ N := by
    exact_mod_cast (show 2*(⌊Real.exp Ξ⌋₊:ℝ) ≤ N by linarith [Nat.floor_le (Real.exp_pos Ξ).le])
  refine ⟨(hP.trans (quadForm_diagonal_closed (Nat.pos_of_ne_zero (NeZero.ne N)) hM _)).trans hD.symm,
    hD.trans ?_⟩
  rw [Finset.sum_filter]
  symm
  apply tsum_eq_sum_Icc_of_zero
  · simp
  · intro n hn
    have hx : Real.exp Ξ < (n:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hn)
    simp [Hcontour_eq_zero_above_fourier_band hα hβ hΞ v ha hb hx]

/-- The half-band K-block theorem also holds for two copies of the same
vertical line with independent boundary data. -/
theorem KquadFormBlockC_vanishes_on_closed_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ ≤ (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    KquadFormBlockC N α β h = 0 := by
  by_cases he : α = β
  · subst β
    have hsum : ⇑(v.1 + v.2) =ᵐ[volume] h.1+h.2 := (Lp.coeFn_add v.1 v.2).trans (h1.add h2)
    let L : Type := Lp ℂ 2 (volume : Measure ℝ)
    have freq : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 (v.1+v.2) : L) x = 0 := by
      rw [FourierTransform.fourier_add]
      filter_upwards [ha,hb,Lp.coeFn_add (𝓕 v.1 : L) (𝓕 v.2 : L)] with x hA hB hE hx
      simp [hE,hA hx,hB hx]
    have hz : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 (0:L) : L) x = 0 := by
      rw [FourierTransform.fourier_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx using fun _ => hx
    have eqv := TquadFormKernel_coincident (α/2) (h := h) (memLp_KkernelC_two (N := N) hα hα hα' hα')
      ((memLp_congr_ae h1).mp (Lp.memLp v.1)) ((memLp_congr_ae h2).mp (Lp.memLp v.2))
    exact eqv.trans (KquadFormBlockC_vanishes_on_fourier_band hα (by linarith) hα' (by linarith)
      (by linarith : α ≠ α/2) hΞ hband (v.1+v.2,0) (h.1+h.2,0) hsum (Lp.coeFn_zero ..) freq hz)
  · exact KquadFormBlockC_vanishes_on_fourier_band hα hβ hα' hβ' he hΞ hband v h h1 h2 ha hb

/-- Corollary 3.3 on the closed half-band, for arbitrary independent L²
representatives on any two open-Beta lines, including coincident lines. -/
theorem T_Nc_vanishes_on_closed_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2)
    (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ ≤ (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    TquadForm N (KNc N) α β h = 0 := by
  have hPD := (PD_diagonal_tsum_on_closed_fourier_band (N := N) hα hβ hΞ hband v h h1 h2 ha hb).1
  rw [residual_form_eq_blocks_L2 hα hβ hα' hβ' ((memLp_congr_ae h1).mp (Lp.memLp v.1)) ((memLp_congr_ae h2).mp (Lp.memLp v.2)),
    hPD,neg_add_cancel,KquadFormBlockC_vanishes_on_closed_fourier_band hα hβ hα' hβ' hΞ hband v h h1 h2 ha hb,
    add_zero]

end BandCollapse
