import Quant
import PDFourierBand

/-! # Quantitative collapse of the two-line contour form -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
open ArithmeticFunction
namespace BandCollapse

/-- The contour norm induced by arclength on the disjoint union of its two lines. -/
def contourL2Norm (v : ContourSpace) : ℝ := Real.sqrt (‖v.1‖^2 + ‖v.2‖^2)

private theorem lineKernel_class_sq {σ : ℝ} (hσ : 0 < 1+σ) (n : ℕ) :
    ‖(memLp_lineKernel hσ n).toLp _‖^2 = Real.pi/(1+σ) := by
  rw [norm_Lp_two_sq_eq_integral, ← integral_norm_sq_lineKernel hσ n]
  apply integral_congr_ae
  filter_upwards [(memLp_lineKernel hσ n).coeFn_toLp] with t ht
  rw [ht]

/-- The exponential-kernel bound with the exact factor √(2π), for the
arithmetic coefficient of any two square-integrable contour functions. -/
theorem HKernelBound_Hcontour {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v : ContourSpace) :
    HKernelBound (fun n => Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n v)
      (Bcoef α β) (contourL2Norm v) := by
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Hcontour,Hline,Real.zero_rpow (neg_ne_zero.mpr hα.ne'),Real.zero_rpow (neg_ne_zero.mpr hβ.ne')]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let k := fun (σ : ℝ) (hσ : 0 < 1+σ) => Real.rpow (n:ℝ) (-σ)*‖(memLp_lineKernel hσ n).toLp _‖
  have ksq (σ : ℝ) (hσ : 0 < 1+σ) :
      (k σ hσ)^2 = (2*Real.pi)*(n:ℝ)^2*(Real.rpow (n:ℝ) (-2-2*σ)/(2*(1+σ))) := by
    have ep : (n:ℝ)^2 * Real.rpow (n:ℝ) (-2-2*σ) = (Real.rpow (n:ℝ) (-σ))^2 := by
      simp only [Real.rpow_eq_pow]
      calc (n:ℝ)^2 * (n:ℝ)^(-2-2*σ) = (n:ℝ)^(2+(-2-2*σ)) := by rw [Real.rpow_add hnR]; norm_num
           _ = (n:ℝ)^((-σ)*(2:ℕ)) := by congr 1; push_cast; ring
           _ = _ := Real.rpow_mul_natCast hnR.le _ 2
    dsimp [k]
    simp only [Real.rpow_eq_pow] at ep
    rw [mul_pow, lineKernel_class_sq hσ n, ← ep]
    field_simp
  have ha : 0 < 1+α := by linarith
  have hb : 0 < 1+β := by linarith
  have qual : (k α ha)^2+(k β hb)^2 = (Real.sqrt (2*Real.pi)*(n:ℝ)*Real.sqrt (Bcoef α β n))^2 := by
    rw [ksq α ha,ksq β hb,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Bcoef_pos ha hb hn).le]
    unfold Bcoef
    ring
  apply (norm_Hcontour_le ha hb n v).trans
  change k α ha * ‖v.1‖ + k β hb * ‖v.2‖ ≤ _
  have hr : 0 ≤ Real.sqrt (2*Real.pi)*(n:ℝ)*Real.sqrt (Bcoef α β n)*contourL2Norm v := by
    unfold contourL2Norm
    positivity
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hr
  rw [mul_pow,← qual,contourL2Norm,Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (k α ha * ‖v.2‖ - k β hb * ‖v.1‖)]

/-- Pairs in the explicit upper bound for the off-diagonal contribution. -/
def quantitativePairs (N M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => p.1 ≠ p.2 ∧ Nat.Coprime (p.1*p.2) N ∧
    (p.2 ≡ p.1 [MOD N] ∨ (p.1+p.2)%N=0))

/-- The coefficient multiplying the squared contour norm. -/
def quantitativeConstant (N M : ℕ) (α β : ℝ) : ℝ :=
  2*Real.pi * ∑ p ∈ quantitativePairs N M, (vonMangoldt p.1 : ℝ)*(vonMangoldt p.2 : ℝ)*
    Real.sqrt ((p.1:ℝ)*p.2)*Real.sqrt (Bcoef α β p.1 * Bcoef α β p.2)

private theorem charFactor_self_large {N : ℕ} (hN : 2 < N) (m : ℕ) :
    charFactorNat N m m = if Nat.Coprime m N then 1 else 0 := by
  by_cases hc : Nat.Coprime m N
  · have hm : Nat.Coprime (m*m) N := hc.mul_left hc
    have hne : (m+m)%N ≠ 0 := by
      intro h
      have hd : N ∣ 2*m := by simpa only [two_mul] using Nat.dvd_of_mod_eq_zero h
      exact (not_le_of_gt hN) (Nat.le_of_dvd (by decide : 0<2) (hc.symm.dvd_of_dvd_mul_right hd))
    simp only [charFactorNat,ite_eq_left hc,ite_eq_left hm,ite_eq_left (Nat.ModEq.refl m),ite_eq_right hne,sub_zero]
  · have hm : ¬ Nat.Coprime (m*m) N := fun h => hc (h.coprime_dvd_left (dvd_mul_right m m))
    simp [charFactorNat,hc,hm]

/-- Exact signed off-diagonal expansion of the difference. -/
theorem quadForm_sub_diagonal {N M : ℕ} (hN : 2 < N) (H : ℕ → ℂ) :
    quadForm M H (charFactorNat N) -
      (∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n N),
        (vonMangoldt n : ℂ)^2/(n:ℂ)*H n*starRingEnd ℂ (H n)) =
    ∑ p ∈ quantitativePairs N M, lambdaWeight p.1 p.2*H p.1*starRingEnd ℂ (H p.2)*charFactorNat N p.1 p.2 := by
  let F := fun m n => lambdaWeight m n * H m * starRingEnd ℂ (H n)
  let S := Finset.Icc 1 M
  have diag : (∑ n ∈ S.filter (fun n => Nat.Coprime n N),
      (vonMangoldt n : ℂ)^2/(n:ℂ)*H n*starRingEnd ℂ (H n)) =
      ∑ m ∈ S, ∑ n ∈ S, if n=m then F m n * charFactorNat N m n else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq' _ _ _,ite_eq_left hm,charFactor_self_large hN]
    dsimp only [F]
    rw [lambdaWeight_self (Finset.mem_Icc.mp hm).1]
    by_cases h : Nat.Coprime m N <;> simp [h]
  change (∑ m ∈ S, ∑ n ∈ S, F m n * charFactorNat N m n) - _ = _
  rw [diag, ← Finset.sum_sub_distrib,quantitativePairs, Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  change F m n * charFactorNat N m n - (if n=m then _ else 0) =
    if m ≠ n ∧ Nat.Coprime (m*n) N ∧ (n ≡ m [MOD N] ∨ (m+n)%N=0) then F m n * charFactorNat N m n else 0
  by_cases he : m=n
  · subst n; simp
  by_cases hc : Nat.Coprime (m*n) N
  · by_cases hmod : n ≡ m [MOD N] ∨ (m+n)%N=0
    · rw [ite_eq_right (Ne.symm he),sub_zero,ite_eq_left ⟨he,hc,hmod⟩]
    · rw [ite_eq_right (Ne.symm he),sub_zero,ite_eq_right (fun h => hmod h.2.2)]
      simp only [charFactorNat,ite_eq_left hc,ite_eq_right (not_or.mp hmod).1,
        ite_eq_right (not_or.mp hmod).2,sub_zero,mul_zero]
  · rw [ite_eq_right (Ne.symm he),sub_zero,ite_eq_right (fun h => hc h.2.1)]
    simp only [charFactorNat,ite_eq_right hc,mul_zero]

/-- The finite congruence sum contributes at most the paper's explicit
constant times the squared norm of the contour input. -/
theorem norm_quadForm_sub_diagonal_le {N M : ℕ} (hN : 2 < N) {α β r : ℝ} {H : ℕ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (hH : HKernelBound H (Bcoef α β) r) :
    ‖quadForm M H (charFactorNat N) -
      (∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n N),
        (vonMangoldt n : ℂ)^2/(n:ℂ)*H n*starRingEnd ℂ (H n))‖ ≤ quantitativeConstant N M α β * r^2 := by
  rw [quadForm_sub_diagonal hN, quantitativeConstant, mul_assoc, Finset.sum_mul,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have hC : ‖charFactorNat N p.1 p.2‖ ≤ 1 := by
    unfold charFactorNat
    split_ifs <;> norm_num
  have hB (n : ℕ) : 0 ≤ Bcoef α β n := by
    unfold Bcoef
    exact add_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith))
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith))
  rw [norm_mul]
  calc _ ≤ ‖lambdaWeight p.1 p.2 * H p.1 * starRingEnd ℂ (H p.2)‖ := mul_le_of_le_one_right (norm_nonneg _) hC
       _ ≤ _ := (term_bound hr hB hH (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1).trans_eq (by ring)

/-- The quantitative collapse for the actual P and D kernels on the two-line
Fourier band. The contour is measured with the sum of the two arclength
measures, so its squared norm is the sum of the squared line norms. -/
theorem quantitative_collapse_on_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hwide : Real.exp Ξ < (N:ℝ)^2/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    ‖TquadFormKernel (Pkernel N) α β h + DquadForm N α β h‖ ≤
      quantitativeConstant N ⌊Real.exp Ξ⌋₊ α β * (contourL2Norm v)^2 := by
  have H := HKernelBound_Hcontour hα hβ v
  have hr : 0 ≤ contourL2Norm v := Real.sqrt_nonneg _
  by_cases hN : 2 < N
  · obtain ⟨hP,hD⟩ := PD_formulas_on_fourier_band (N := N) hα hβ hΞ (Nat.lt_floor_add_one _) v h h1 h2 ha hb
    rw [hP,← sub_neg_eq_add, hD]
    exact norm_quadForm_sub_diagonal_le hN hα hβ hr H
  · have hn : (N:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_not_gt hN
    have hx : Real.exp Ξ < (1:ℝ)+1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (N:ℝ)+2 by positivity)]
    obtain ⟨hP,hD⟩ := PD_formulas_on_fourier_band (N := N) (M := 1) hα hβ hΞ (by simpa using hx) v h h1 h2 ha hb
    rw [hP,← sub_neg_eq_add,hD]
    simp [quadForm,lambdaWeight,Finset.sum_filter]
    exact mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (sq_nonneg _)

/-- The coefficient of the weighted pair count, equal to B₁ on the two lines. -/
theorem quantitativeConstant_le_weightedCount (N M : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    quantitativeConstant N M α β ≤ 2*Real.pi * Bcoef α β 1 * weightedCount N M := by
  let κ := 1/(2*(1+α))+1/(2*(1+β))
  have hk : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ : Bcoef α β 1 = κ := by simp [Bcoef,κ]
  have B {m : ℕ} (hm : 1 ≤ m) : (m:ℝ)^2 * Bcoef α β m ≤ κ := by
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hmp : 0 < (m:ℝ) := by positivity
    have one (σ : ℝ) (hσ : 0 < σ) :
        (m:ℝ)^2 * (Real.rpow (m:ℝ) (-2-2*σ)/(2*(1+σ))) ≤ 1/(2*(1+σ)) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [Real.rpow_eq_pow]
      calc (m:ℝ)^2 * (m:ℝ)^(-2-2*σ) = (m:ℝ)^(2+(-2-2*σ)) := by rw [Real.rpow_add hmp]; norm_num
           _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hmr (by linarith)
    rw [Bcoef,mul_add]; exact add_le_add (one α hα) (one β hβ)
  rw [quantitativeConstant,hκ,mul_assoc (2*Real.pi) κ _,weightedCount]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hn1 := (Finset.mem_Icc.mp hn).1
  let x := (p.1:ℝ)*p.2
  have hx : 0 < x := mul_pos (by exact_mod_cast hm1) (by exact_mod_cast hn1)
  have Bm := (Bcoef_pos (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) hm1).le
  have Bn := (Bcoef_pos (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) hn1).le
  have hs : x*Real.sqrt (Bcoef α β p.1 * Bcoef α β p.2) ≤ κ := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hk
    rw [mul_pow,Real.sq_sqrt (mul_nonneg Bm Bn)]
    calc _ = ((p.1:ℝ)^2 * Bcoef α β p.1)*((p.2:ℝ)^2 * Bcoef α β p.2) := by dsimp [x]; ring
         _ ≤ κ*κ := mul_le_mul (B hm1) (B hn1) (mul_nonneg (sq_nonneg _) Bn) hk
         _ = _ := (sq κ).symm
  let L := (vonMangoldt p.1 : ℝ)*(vonMangoldt p.2 : ℝ)
  change L * Real.sqrt x * _ ≤ κ*(L / Real.sqrt x)
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hx)]
  calc _ = L*(x * Real.sqrt (Bcoef α β p.1 * Bcoef α β p.2)) := by
           linear_combination (norm := ring_nf) (L * Real.sqrt (Bcoef α β p.1 * Bcoef α β p.2)) * Real.mul_self_sqrt hx.le
       _ ≤ L*κ := mul_le_mul_of_nonneg_left hs (by unfold L; positivity)
       _ = _ := mul_comm _ _

end BandCollapse
