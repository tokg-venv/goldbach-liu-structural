import KAppendixRiesz
import QuantitativeContour
import UH

/-! # Physical windows on the two-line contour -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology
namespace BandCollapse

/-- The angular-frequency normalisation of the Appendix produces the
Fourier–Laplace transform of the Hardy space at every complex argument. -/
theorem holBand_appendixDensity_eq_UH (p : ℝ → ℂ) (s : ℂ) :
    holBand (appendixDensity p) s = UH p s := by
  let c := 2*Real.pi
  let F := fun y : ℝ => p y * Complex.exp (s*y)
  have hc : 0 < c := by dsimp [c]; positivity
  have h (t : ℝ) : appendixDensity p t * Complex.exp (2*Real.pi*(t:ℂ)*s) =
      (Real.sqrt c : ℂ)*F (c*t) := by dsimp [F,c,appendixDensity]; push_cast; ring_nf
  rw [holBand]; simp_rw [h]
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hc),Complex.real_smul,
    ← mul_assoc]
  unfold UH
  congr 1
  have hsq : (Real.sqrt c : ℂ)^2 = (c:ℂ) := by exact_mod_cast Real.sq_sqrt hc.le
  change (Real.sqrt c:ℂ)*↑c⁻¹ = 1/(Real.sqrt c:ℂ)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne',Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne']
  linear_combination hsq

/-- The arithmetic line pairing on a compact band, at an integer, is the
conjugate of its physical positive-scale transform. -/
theorem HcontourAt_appendix_eq_Lplus {α β Ξ : ℝ} {p : ℝ → ℂ}
    (hΞ : 0 ≤ Ξ) (hp : AppendixProfile Ξ p) (hα : -1 < α) (hβ : -1 < β) (hab : α ≠ β)
    {n : ℕ} (hn : 0 < n) :
    HcontourAt (conjContour (appendixContour α β p)) α β n = starRingEnd ℂ (Lplus Ξ α β p n) := by
  let g := appendixContour α β p
  have he := KscaleLine_sum_eq_Lplus (appendixBand_of_angularProfile hΞ hp α β) hα hβ hab
    (x := (n:ℝ)) (by exact_mod_cast hn)
  rw [appendixProfileOfDensity_appendixDensity] at he
  have one (σ : ℝ) (f : ℝ → ℂ) : KscaleLine σ f (n:ℝ) = KAt f σ n := by
    simpa only [KscaleLine,Complex.ofReal_natCast] using integral_conj_line_eq σ f n
  rw [one,one] at he
  rw [← he]
  simp only [map_add,KAt,starRingEnd_self_apply]
  rfl

/-- Translate and reflection integrals evaluated in the physical scale, with
the normalising factor from the change of variables x=Nu cancelled. -/
def windowModel (v : ℝ → ℂ) (k : ℝ) : ℝ :=
  2*(∫ u : ℝ, starRingEnd ℂ (v u)*v (u+k)).re -
    (∫ u : ℝ, starRingEnd ℂ (v u)*v (k-u)).re

theorem Fh_eq_windowModel {N Ξ α β k : ℝ} {p v : ℝ → ℂ}
    (hN : 0 < N) (hk : 0 ≤ k) (h0 : ∀ u, u ≤ 0 → v u = 0)
    (hL : ∀ x, 0 < x → Lplus Ξ α β p x = (Real.sqrt (x/N) : ℂ)*v (x/N)) :
    Fh Ξ α β p (k*N) = windowModel v k := by
  have hroot : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne'
  have hNr : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hsq : (Real.sqrt N:ℂ)^2 = (N:ℂ) := by exact_mod_cast Real.sq_sqrt hN.le
  have hw (x : ℝ) : weightedLplus Ξ α β p x = v (x/N)/(Real.sqrt N:ℂ) := by
    by_cases hx : 0 < x
    · rw [weightedLplus_eq_cpow_mul hx,hL x hx]
      have e : (x:ℂ)^(-(1/2:ℂ)) = (Real.sqrt x:ℂ)⁻¹ := by
        rw [Complex.cpow_neg,Real.sqrt_eq_rpow,Complex.ofReal_cpow hx.le]; push_cast; rfl
      rw [e,Real.sqrt_div hx.le,Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne',hroot]
    · rw [weightedLplus_eq_zero_of_nonpos (le_of_not_gt hx),h0 _ (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hN.le),zero_div]
  have scale (j : ℝ → ℝ) (J : ℝ → ℝ) (he : ∀ x, j x/N = J (x/N)) :
      (∫ x : ℝ, starRingEnd ℂ (weightedLplus Ξ α β p x) * weightedLplus Ξ α β p (j x)) =
      ∫ u : ℝ, starRingEnd ℂ (v u)*v (J u) := by
    let f := fun u : ℝ => starRingEnd ℂ (v u)*v (J u)
    have val (x : ℝ) : starRingEnd ℂ (weightedLplus Ξ α β p x) * weightedLplus Ξ α β p (j x) = (N:ℂ)⁻¹*f (x/N) := by
      rw [hw,hw,he,map_div₀,Complex.conj_ofReal]
      dsimp [f]
      field_simp [hroot,hNr]
      rw [hsq]; ring
    simp_rw [val]
    rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hN,Complex.real_smul,← mul_assoc,inv_mul_cancel₀ hNr,one_mul]
  rw [Fh,I1_eq_integral_weightedLplus (mul_nonneg hk hN.le),I3_eq_integral_weightedLplus]
  rw [scale (fun x => x+k*N) (fun u => u+k) (fun x => by field_simp),
      scale (fun x => k*N-x) (fun u => k-u) (fun x => by field_simp)]
  rfl


/-- The signed finite congruence sum in physical coordinates, acting on
two possibly different windows. -/
def windowArithmetic (N M : ℕ) (f g : ℝ → ℂ) : ℂ :=
  (N:ℂ)⁻¹ * ∑ p ∈ quantitativePairs N M,
    (ArithmeticFunction.vonMangoldt p.1 : ℂ)*(ArithmeticFunction.vonMangoldt p.2 : ℂ)*
      starRingEnd ℂ (g ((p.1:ℝ)/N))*f ((p.2:ℝ)/N)*charFactorNat N p.1 p.2

private theorem lambdaWeight_window {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 0 < N)
    (u v : ℂ) :
    lambdaWeight m n * starRingEnd ℂ ((Real.sqrt ((m:ℝ)/N) : ℂ)*u) *
        starRingEnd ℂ (starRingEnd ℂ ((Real.sqrt ((n:ℝ)/N) : ℂ)*v)) =
    (N:ℂ)⁻¹ * ((ArithmeticFunction.vonMangoldt m : ℂ)*(ArithmeticFunction.vonMangoldt n : ℂ)*
      starRingEnd ℂ u*v) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e : (Real.sqrt (N:ℝ):ℂ)^2 = (N:ℂ) := by exact_mod_cast Real.sq_sqrt hN'.le
  simp only [lambdaWeight,starRingEnd_self_apply,map_mul,map_div₀,Complex.conj_ofReal,Real.sqrt_mul hm'.le,
    Real.sqrt_div hm'.le,Real.sqrt_div hn'.le,Complex.ofReal_mul,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm').ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn').ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN').ne', Nat.cast_ne_zero.mpr hN.ne']
  linear_combination (norm := ring_nf) -(ArithmeticFunction.vonMangoldt m : ℂ)*(ArithmeticFunction.vonMangoldt n : ℂ)*(starRingEnd ℂ u)*v*e

/-- Beyond twice the upper support endpoint, both a translate and a
reflection of the positive window have zero overlap with that window. -/
theorem windowModel_eq_zero {b k : ℝ} {v : ℝ → ℂ}
    (hv : ∀ u, v u ≠ 0 → 0 < u ∧ u ≤ b) (hb : 2*b < k) :
    windowModel v k = 0 := by
  have vanish (u : ℝ) :
      starRingEnd ℂ (v u)*v (u+k) = 0 ∧ starRingEnd ℂ (v u)*v (k-u) = 0 := by
    by_cases hu : v u = 0
    · simp [hu]
    have h := hv u hu
    have ht : v (u+k) = 0 := by by_contra hn; linarith [(hv _ hn).2]
    have hr : v (k-u) = 0 := by by_contra hn; linarith [(hv _ hn).2]
    simp [ht,hr]
  simp only [windowModel,funext (fun u => (vanish u).1),funext (fun u => (vanish u).2)]
  simp

theorem windowModel_tsum_eq_finite {N K : ℕ} {b : ℝ} {v : ℝ → ℂ}
    (hv : ∀ u, v u ≠ 0 → 0 < u ∧ u ≤ b) (hK : 2*b < (K:ℝ)+1) :
    (∑' k : ℕ, (singularSeries ((k+1)*N):ℂ)*(windowModel v (k+1):ℂ)) =
      ∑ k ∈ Finset.range K, (singularSeries ((k+1)*N):ℂ)*(windowModel v (k+1):ℂ) := by
  apply tsum_eq_sum
  intro k hk
  have h : (K:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  simp [windowModel_eq_zero hv (k := (k:ℝ)+1) (by linarith)]

/-- Evaluation of the complete continued residual quadratic form in physical
coordinates. The profile may be complex. The model term contains the translate and reflection correlations. -/
theorem residual_form_of_window {N M : ℕ} [NeZero N] {α β Ξ : ℝ} {p v : ℝ → ℂ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hΞ : 0 ≤ Ξ) (hcut : Real.exp Ξ < (M:ℝ)+1) (hp : AppendixProfile Ξ p)
    (h0 : ∀ x, x ≤ 0 → v x = 0)
    (hL : ∀ x, 0 < x → Lplus Ξ α β p x = (Real.sqrt (x/N) : ℂ)*v (x/N)) :
    TquadForm N (KNc N) α β (appendixContour α β p) =
      windowArithmetic N M v v -
        ∑' k : ℕ, (singularSeries ((k+1)*N):ℂ)*(windowModel v (k+1):ℂ) := by
  let g := appendixContour α β p
  let D := appendixDensity p
  have B := appendixBand_of_angularProfile hΞ hp α β
  obtain ⟨hiP,hiD,hP,hD⟩ := PD_formulas_of_densities (N := N) hα hβ hΞ hcut B.smooth B.smooth B.support B.support
  have data (σ : ℝ) : Measurable (fun t => holBand D (onLine σ t)) :=
    (((show Differentiable ℂ (holBand D) from holBand_differentiableAt B.compact B.smooth).continuous).comp
      (by unfold onLine; fun_prop)).measurable
  have hiK := kernelIntegrable_KkernelC_of_integrable (N := N) (h := g) hα hβ hα' hβ' (data α) (data β)
    (holBand_integrable_line B.compact B.smooth α) (holBand_integrable_line B.compact B.smooth β)
  have he := hadd_holds_of_model (KNc N) hiP hiD hiK
  change TquadForm N (KNc N) α β g = TquadFormKernel (Pkernel N) α β g + DquadForm N α β g + KquadFormBlockC N α β g at he
  let H := HcontourAt (conjContour g) α β
  have hH {n : ℕ} (hn : 0 < n) : H n = starRingEnd ℂ (((Real.sqrt ((n:ℝ)/N)):ℂ)*v ((n:ℝ)/N)) :=
    (HcontourAt_appendix_eq_Lplus hΞ hp (by linarith) (by linarith) hab hn).trans (congrArg _ (hL n (by exact_mod_cast hn)))
  have hPD : TquadFormKernel (Pkernel N) α β g + DquadForm N α β g = windowArithmetic N M v v := by
    change TquadFormKernel (Pkernel N) α β g = quadForm M H (charFactorNat N) at hP
    change -DquadForm N α β g = ∑ n ∈ Finset.Icc 1 M with n.Coprime N, (ArithmeticFunction.vonMangoldt n : ℂ)^2/(n:ℂ)*H n*starRingEnd ℂ (H n) at hD
    rw [hP, ← sub_neg_eq_add,hD,quadForm_sub_diagonal hN,windowArithmetic,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hn1 := (Finset.mem_Icc.mp hn).1
    change lambdaWeight q.1 q.2 * H q.1 * starRingEnd ℂ (H q.2) * _ = _
    rw [hH hm1,hH hn1,lambdaWeight_window hm1 hn1 (by omega : 0 < N)]
    ring
  have hK := KquadFormBlockC_closed_form (N := N) B hα hβ hα' hβ' hab
  rw [appendixProfileOfDensity_appendixDensity] at hK
  rw [he,hPD,hK,sub_eq_add_neg]
  congr 1
  apply congrArg Neg.neg
  apply tsum_congr; intro k
  push_cast
  rw [Fh_eq_windowModel (by exact_mod_cast (show 0 < N by omega)) (by positivity) h0 hL]

/-- The full residual quadratic form on any real smooth window of compact
positive support. The frequency data and two contour traces are specified
by the Riesz formula. -/
theorem residual_form_riesz_window {N : ℕ} [NeZero N] {α β a b : ℝ} {φ : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < a) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    let p := fun y => (rieszAngularProfile N α β φ y : ℂ)
    let v := fun u => (φ u : ℂ)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Ξ ≥ B,
      TquadForm N (KNc N) α β (fun t => UH p (onLine α t),fun t => UH p (onLine β t)) =
        windowArithmetic N ⌊Real.exp Ξ⌋₊ v v -
          ∑ k ∈ Finset.range ⌊2*b⌋₊, (singularSeries ((k+1)*N):ℂ)*(windowModel v (k+1):ℂ) := by
  dsimp only
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨B,hB,hrec⟩ := exists_riesz_window_band hn ha hab hφ hs
  refine ⟨B,hB,fun Ξ hΞ => ?_⟩
  obtain ⟨hp,hL⟩ := hrec Ξ hΞ
  have hv (u : ℝ) (h : (φ u : ℂ) ≠ 0) : 0 < u ∧ u ≤ b := by
    have hs' : u ∈ Set.Icc a b := by by_contra hu; exact h (by rw [hs u hu]; rfl)
    exact ⟨ha.trans_le hs'.1,hs'.2⟩
  rw [← windowModel_tsum_eq_finite hv (Nat.lt_floor_add_one (2*b))]
  simpa only [appendixContour,holBand_appendixDensity_eq_UH] using
    residual_form_of_window hN hα hβ hα' hβ' hab (hB.trans hΞ) (Nat.lt_floor_add_one _) hp
      (v := fun u => (φ u : ℂ)) (fun u hu => by rw [hs u (fun h => by linarith [h.1])]; rfl) hL

end BandCollapse
