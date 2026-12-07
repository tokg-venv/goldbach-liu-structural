import LiLiuOneSided
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # Exact fixed-modulus spectral bounds from negative-frequency Hardy inputs -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach MeasureTheory
namespace BandCollapse

private theorem norm_le_iff_diagonal_test {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (hs : IsSelfAdjoint A)
    {t : ℝ} (ht : 0 < t) :
    ‖A‖ ≤ t ↔ ∀ x : E, |(inner ℂ (A x) x).re| ≤ t*‖x‖^2 := by
  constructor
  · intro h x
    calc
      _ ≤ ‖inner ℂ (A x) x‖ := Complex.abs_re_le_norm _
      _ ≤ ‖A x‖*‖x‖ := norm_inner_le_norm _ _
      _ ≤ (t*‖x‖)*‖x‖ := by gcongr; exact (A.le_opNorm x).trans (by gcongr)
      _ = _ := by ring
  · intro test
    rw [A.norm_eq_iSup_rayleighQuotient (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs)]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simp [hx,ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf,ht.le]
    · change |(inner ℂ (A x) x).re / ‖x‖^2| ≤ t
      rw [abs_div,abs_sq,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
      exact test x

/-- With a zero compression to H, the two inequalities for ±A reduce by
completing the square in the H component. The projected output retains
the full contribution of the mixed block. -/
theorem norm_le_iff_zero_compression_tail {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : Submodule ℂ E) [CompleteSpace H]
    (A : E →L[ℂ] E) (hs : IsSelfAdjoint A)
    (hz : H.orthogonalProjectionOnto.comp (A.comp H.subtypeL) = 0) {t : ℝ} (ht : 0<t) :
    ‖A‖ ≤ t ↔ ∀ y ∈ Hᗮ, ‖H.starProjection (A y)‖^2+t*|(inner ℂ (A y) y).re| ≤ t^2*‖y‖^2 := by
  let P := H.starProjection
  have proj (x : E) (hx : x ∈ H) (w : E) : inner ℂ (P w) x = inner ℂ w x :=
    H.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨x,hx⟩ w
  have diag (x : E) (hx : x ∈ H) : inner ℂ (A x) x = 0 := by
    rw [← proj x hx (A x)]
    have h := congrArg (fun C : H →L[ℂ] H => ((C ⟨x,hx⟩ : H) : E)) hz
    change P (A x) = 0 at h
    rw [h,inner_zero_left]
  have pyth {x y : E} (hxy : inner ℂ x y = 0) : ‖x+y‖^2 = ‖x‖^2+‖y‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy
  have symm (x y : E) : inner ℂ (A x) y = inner ℂ x (A y) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs) x y
  have split (x y : E) (hx : x ∈ H) : (inner ℂ (A (x+y)) (x+y)).re =
      2*(inner ℂ (P (A y)) x).re + (inner ℂ (A y) y).re := by
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,diag x hx,zero_add,
      symm x y,proj x hx]
    simp only [Complex.add_re]
    have e := inner_re_symm (𝕜:=ℂ) x (A y)
    change (inner ℂ x (A y)).re = (inner ℂ (A y) x).re at e
    linarith
  rw [norm_le_iff_diagonal_test A hs ht]
  constructor
  · intro all y hy
    let b := P (A y)
    have hb : b ∈ H := H.starProjection_apply_mem _
    let z := (inner ℂ (A y) y).re
    have test (r : ℝ) : |2*r*‖b‖^2+z| ≤ t*(r^2*‖b‖^2+‖y‖^2) := by
      let x := (r:ℂ) • b
      have hx := H.smul_mem (r:ℂ) hb
      have hxy := (H.mem_orthogonal y).mp hy x hx
      have e := all (x+y)
      rw [split x y hx,pyth hxy] at e
      have hxnorm : ‖x‖^2 = r^2*‖b‖^2 := by simp only [x,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      have mix : (inner ℂ b x).re = r*‖b‖^2 := by
        rw [show x = (r:ℂ) • b from rfl,inner_smul_right,inner_self_eq_norm_sq_to_K]
        simp [Complex.mul_re,Complex.mul_im,pow_two]
      rw [hxnorm] at e
      change |2*(inner ℂ b x).re+z| ≤ _ at e
      rwa [mix,← mul_assoc] at e
    change ‖b‖^2+t*|z| ≤ t^2*‖y‖^2
    have pp := (le_abs_self _).trans (test (1/t))
    have nn := (neg_le_abs _).trans (test (-(1/t)))
    have eqp : t*(t*((1/t)^2*‖b‖^2+‖y‖^2)) = ‖b‖^2+t^2*‖y‖^2 := by field_simp
    rcases le_or_gt 0 z with sign | sign
    · rw [abs_of_nonneg sign]
      have h := mul_le_mul_of_nonneg_left pp ht.le
      rw [eqp,show t*(2*(1/t)*‖b‖^2+z) = 2*‖b‖^2+t*z by field_simp] at h
      linarith
    · rw [abs_of_neg sign]
      have h := mul_le_mul_of_nonneg_left nn ht.le
      rw [neg_sq,eqp,show t*(-(2*(-(1/t))*‖b‖^2+z)) = 2*‖b‖^2-t*z by field_simp; ring] at h
      linarith
  · intro tail v
    let x := P v
    let y := v-x
    have hx : x ∈ H := H.starProjection_apply_mem _
    have hy : y ∈ Hᗮ := H.sub_starProjection_mem_orthogonal _
    have hxy := (H.mem_orthogonal y).mp hy x hx
    have decomp : v = x+y := by dsimp [y]; abel
    rw [decomp,split x y hx,pyth hxy]
    have coeff := tail y hy
    let b := ‖P (A y)‖
    let z := (inner ℂ (A y) y).re
    have mixed := (Complex.abs_re_le_norm (inner ℂ (P (A y)) x)).trans (norm_inner_le_norm _ _)
    calc
      _ ≤ |2*(inner ℂ (P (A y)) x).re|+|z| := abs_add_le _ _
      _ ≤ 2*b*‖x‖+|z| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; dsimp [b]; linarith
      _ ≤ t*(‖x‖^2+‖y‖^2) := by
        apply le_of_mul_le_mul_left _ ht
        change b^2+t*|z| ≤ t^2*‖y‖^2 at coeff
        nlinarith only [coeff,sq_nonneg (t*‖x‖-b)]

/-- Quadratic test involving only a negative-tail input. The two terms
measure its output projected above the cutoff and its diagonal pairing. -/
def negativeTailQuadraticBound (N : ℕ) [NeZero N] {a : ℝ} (ha : a<beta) (t : ℝ) : Prop :=
  let c := Real.log ((N:ℝ)/2)
  let H := originalHardyAbove a beta c
  let A := residualOperator ha N
  ∀ y : ConditionalGoldbach.HardySpace a beta, (∀ᵐ τ ∂hardyMeasure a beta, -c < τ → y τ = 0) →
    ‖H.starProjection (A y)‖^2+t*|(inner ℂ (A y) y).re| ≤ t^2*‖y‖^2

theorem original_norm_le_iff_negative_tail_quadratic {N : ℕ} [NeZero N] (hN : 4≤N)
    {a t : ℝ} (ha0 : 0<a) (ha : a<beta) (ht : 0<t) :
    ‖residualOperator ha N‖ ≤ t ↔ negativeTailQuadraticBound N ha t := by
  let H := originalHardyAbove a beta (Real.log ((N:ℝ)/2))
  have cut : Real.exp (Real.log ((N:ℝ)/2)) ≤ (N:ℝ)/2 := (Real.exp_log (by positivity)).le
  have comp := original_residual_compression_zero_on_half_line hN ha0 ha cut
  have hs := (residualOperator_spec_at a N ha0 hN (GoldbachSpectral435.Unconditional.local_GRH N) ha).2.2.2.1
  rw [norm_le_iff_zero_compression_tail H _ hs comp ht]
  simp only [H,mem_originalHardyAbove_orthogonal,negativeTailQuadraticBound]

/-- An actual failure of a positive bound always admits a strictly
violating input supported on the negative tail. -/
theorem exists_negative_tail_test_of_norm_gt {N : ℕ} [NeZero N] (hN : 4≤N)
    {a t : ℝ} (ha0 : 0<a) (ha : a<beta) (ht : 0<t) (fail : t < ‖residualOperator ha N‖) :
    let c := Real.log ((N:ℝ)/2)
    let H := originalHardyAbove a beta c
    let A := residualOperator ha N
    ∃ y : ConditionalGoldbach.HardySpace a beta,
      (∀ᵐ τ ∂hardyMeasure a beta, -c < τ → y τ = 0) ∧
      t^2*‖y‖^2 < ‖H.starProjection (A y)‖^2+t*|(inner ℂ (A y) y).re| := by
  have h := (original_norm_le_iff_negative_tail_quadratic hN ha0 ha ht).not.mp (not_le.mpr fail)
  dsimp only [negativeTailQuadraticBound] at h ⊢
  classical
  by_contra! noWitness
  exact h noWitness

/-- Fixed-modulus criteria for the original quaternion critical line and
zero-free strip, with the original spectral thresholds and no loss in constants. -/
theorem original_spectral_iff_negative_tail_quadratic {N : ℕ} [NeZero N] (hN : 4≤N)
    {a : ℝ} (ha0 : 0<a) (ha : a<beta) :
    (SpectralR N a ha ↔ negativeTailQuadraticBound N ha (spectralScale N)) ∧
    ∀ η : ℝ, 0 < η → η < 1/2 → (SpectralZeroFree N a ha η ↔
      negativeTailQuadraticBound N ha (spectralScale N/(2*Real.sqrt (η*(1-η))))) := by
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ)<N)
  have δ := spectralScale_pos N (by positivity) (ConditionalGoldbach.singularSeries_pos N) hlog
  have spec := residualOperator_has_spectral_data_at a N ha0 hN (GoldbachSpectral435.Unconditional.local_GRH N) ha
  refine ⟨(spectral_R_iff_norm N _ spec δ).trans (original_norm_le_iff_negative_tail_quadratic hN ha0 ha δ),?_⟩
  intro η hp hh
  have pos : 0 < η*(1-η) := mul_pos hp (by linarith)
  exact (spectral_zeroFree_iff_norm N _ spec δ η hp hh).trans
    (original_norm_le_iff_negative_tail_quadratic hN ha0 ha (div_pos δ (mul_pos (by norm_num) (Real.sqrt_pos.mpr pos))))

end BandCollapse
