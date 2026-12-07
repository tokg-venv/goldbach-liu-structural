import ContourBandThreshold
import RieszWindowForm

/-! # The physical cutoff from the lower endpoint of the Fourier support -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- If the angular profile is supported above `-c`, its line functional
vanishes from physical scale `exp c` onwards, including the endpoint.
The enclosing integration band can have any radius. -/
theorem Lplus_zero_of_lower_frequency {Ξ α β c x : ℝ} {p : ℝ → ℂ}
    (hp : ∀ᵐ ξ ∂volume, ξ < -c → p ξ = 0) (hx : Real.exp c ≤ x) :
    Lplus Ξ α β p x = 0 := by
  have hxpos := (Real.exp_pos c).trans_le hx
  have hlog := (Real.le_log_iff_exp_le hxpos).mpr hx
  unfold Lplus
  have hi (σ : ℝ) : (∫ ξ in Set.Icc (-Ξ) (min Ξ (-Real.log x)),
      p ξ * (Real.exp ((1+2*σ)*ξ) : ℂ)) = 0 := by
    apply integral_eq_zero_of_ae
    change ∀ᵐ ξ ∂volume.restrict (Set.Icc (-Ξ) (min Ξ (-Real.log x))), p ξ * (Real.exp ((1+2*σ)*ξ) : ℂ) = 0
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hp,volume.ae_ne (-c)] with ξ hf hne hξ
    have hu := (Set.mem_Icc.mp hξ).2.trans (min_le_right _ _)
    have hl : ξ < -c := lt_of_le_of_ne (by linarith) hne
    simp [hf hl]
  simp only [hi, Finset.sum_const_zero, mul_zero]

/-- The signed single-scale function vanishes above twice the physical
cutoff even if the positive-frequency part extends far past `c`. -/
theorem Fh_zero_of_lower_frequency {Ξ α β c A : ℝ} {p : ℝ → ℂ}
    (hp : ∀ᵐ ξ ∂volume, ξ < -c → p ξ = 0) (hA : 2*Real.exp c ≤ A) :
    Fh Ξ α β p A = 0 := by
  have plus := fun {x : ℝ} (hx : Real.exp c ≤ x) => Lplus_zero_of_lower_frequency
    (Ξ := Ξ) (α := α) (β := β) hp hx
  have first : I1 Ξ α β p A = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx0 : 0 < x := hx
    simp [plus (show Real.exp c ≤ x+A by linarith [Real.exp_pos c])]
  have third : I3 Ξ α β p A = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x _
    by_cases hx : Real.exp c ≤ x
    · simp [Lminus_eq_conj_Lplus,plus hx]
    · simp [plus (show Real.exp c ≤ A-x by linarith)]
  simp [Fh,first,third]

/-- For an L² Hardy profile in an arbitrarily wide finite enclosing band,
the one lower frequency cutoff suffices to annul the whole continued K block. -/
theorem KquadFormBlockC_zero_of_lower_frequency {N : ℕ} [NeZero N] {Ξ α β c : ℝ} {p : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hp : MemLp p 2) (hs : ∀ᵐ ξ ∂volume, Ξ < |ξ| → p ξ = 0)
    (hl : ∀ᵐ ξ ∂volume, ξ < -c → p ξ = 0) (hα : 0 < α) (hβ : 0 < β)
    (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) (hcut : Real.exp c ≤ (N:ℝ)/2) :
    KquadFormBlockC N α β (appendixContour α β p) = 0 := by
  rw [KquadFormBlockC_closed_form_L2 hΞ hp hs hα hβ hα' hβ' hab]
  have h (k : ℕ) : Fh Ξ α β p (((k+1)*N : ℕ):ℝ) = 0 := by
    apply Fh_zero_of_lower_frequency hl
    have hn : N ≤ (k+1)*N := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hr : (N:ℝ) ≤ (((k+1)*N : ℕ):ℝ) := by exact_mod_cast hn
    linarith
  simp only [h, Complex.ofReal_zero, mul_zero, tsum_zero, neg_zero]

/-- The complete residual form on a compact smooth common density. Its
positive-frequency support can extend arbitrarily far beyond the half-modulus cutoff. -/
theorem residual_zero_of_lower_frequency_profile {N : ℕ} [NeZero N] {Ξ α β c : ℝ} {p : ℝ → ℂ}
    (hN : 2 < N) (hΞ : 0 ≤ Ξ) (hp : AppendixProfile Ξ p)
    (hl : ∀ᵐ ξ ∂volume, ξ < -c → p ξ = 0) (hα : 0 < α) (hβ : 0 < β)
    (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) (hcut : Real.exp c ≤ (N:ℝ)/2) :
    TquadForm N (KNc N) α β (appendixContour α β p) = 0 := by
  let g := appendixContour α β p
  let H := HcontourAt (conjContour g) α β
  have B := appendixBand_of_angularProfile hΞ hp α β
  have hHp (n : ℕ) (hn : 1 ≤ n) (hn' : N ≤ 2*n) : H n = 0 := by
    have hr : (N:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hn'
    change HcontourAt (conjContour (appendixContour α β p)) α β n = 0
    rw [HcontourAt_appendix_eq_Lplus hΞ hp (by linarith) (by linarith) hab hn,
      Lplus_zero_of_lower_frequency hl (by linarith),map_zero]
  let M := ⌊Real.exp Ξ⌋₊
  obtain ⟨_,_,hP,hD⟩ := PD_formulas_of_densities (N := N) hα hβ hΞ
    (Nat.lt_floor_add_one _) B.smooth B.smooth B.support B.support
  change TquadFormKernel (Pkernel N) α β g = quadForm M H (charFactorNat N) at hP
  change -DquadForm N α β g = ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n N),
    (ArithmeticFunction.vonMangoldt n : ℂ)^2/(n:ℂ)*H n*starRingEnd ℂ (H n) at hD
  have hPD : TquadFormKernel (Pkernel N) α β g + DquadForm N α β g = 0 := by
    rw [hP, ← sub_neg_eq_add,hD,quadForm_sub_diagonal hN]
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨hpair,off,_,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp hpair
    by_cases hm' : 2*q.1 < N
    · by_cases hn' : 2*q.2 < N
      · simp [charFactorNat_eq_zero (by omega : 0<N) hm' hn' off]
      · simp [hHp q.2 (Finset.mem_Icc.mp hn).1 (le_of_not_gt hn')]
    · simp [hHp q.1 (Finset.mem_Icc.mp hm).1 (le_of_not_gt hm')]
  obtain ⟨v,_,e₁,e₂⟩ := appendixBand_fourier_representation B
  have hm : MemLp p 2 volume := hp.smooth.continuous.memLp_of_hasCompactSupport hp.compact
  have hK := KquadFormBlockC_zero_of_lower_frequency hΞ hm (ae_of_all _ hp.support) hl hα hβ hα' hβ' hab hcut
  change TquadForm N (KNc N) α β g = 0
  rw [residual_form_eq_blocks_L2 hα hβ hα' hβ' ((memLp_congr_ae e₁).mp (Lp.memLp _))
    ((memLp_congr_ae e₂).mp (Lp.memLp _)),hPD,hK,zero_add]

end BandCollapse
