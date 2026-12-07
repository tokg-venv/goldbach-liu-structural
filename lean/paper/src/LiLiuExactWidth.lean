import LiLiuTailThreshold

/-! # The exact endpoint of the original open zero-free strip -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

/-- A nonzero compact spectral realization has a rightmost quaternionic zero.
Its real part is attained even when the rightmost zeros lie on the critical line. -/
theorem spectral_rightmost_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : ℕ) (A : E →L[ℂ] E) (hA : Nonempty (SpectralData A)) (hne : A ≠ 0)
    (hδ : 0 < spectralScale N) :
    let w := spectralWidthFromBound N ‖A‖
    (∃ q : Quaternion ℝ, spectralQuaternion N A q = 0 ∧ q.re = 1-w) ∧
      ∀ q : Quaternion ℝ, spectralQuaternion N A q = 0 → q.re ≤ 1-w := by
  let M := ‖A‖
  let w := spectralWidthFromBound N M
  have hM : 0 < M := norm_pos_iff.mpr hne
  obtain ⟨j,hj⟩ := spectral_norm_attained A hA hne
  change |eigenvalues A j| = M at hj
  have hμ : eigenvalues A j ≠ 0 := abs_pos.mp (hj.trans_gt hM)
  have hs : eigenvalues A j ^ 2 = M ^ 2 := (sq_abs _).symm.trans (congrArg (·^2) hj)
  let c := spectralScale N ^ 2 / (4 * M ^ 2)
  have root (q : Quaternion ℝ) (hq : q * (1-q) = (c : Quaternion ℝ)) :
      spectralQuaternion N A q = 0 := by
    apply (spectralQuaternion_eq_zero_iff N A hA hδ.ne' q).2
    exact ⟨j,hμ,by simpa only [hs] using hq⟩
  change (∃ q : Quaternion ℝ, spectralQuaternion N A q = 0 ∧ q.re = 1-w) ∧ _
  by_cases hsmall : M ≤ spectralScale N
  · have hratio : 1 ≤ spectralScale N ^ 2 / M ^ 2 :=
      (one_le_div (sq_pos_of_pos hM)).2 ((sq_le_sq₀ hM.le hδ.le).2 hsmall)
    have hw : w = 1/2 := by
      simp [w,spectralWidthFromBound,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hratio)]
    have hc : 1/4 ≤ c := by
      change 1/4 ≤ spectralScale N ^ 2 / (4*M^2)
      rw [show spectralScale N ^ 2 / (4*M^2) = (spectralScale N ^ 2 / M^2)/4 by ring]
      linarith
    let q : Quaternion ℝ := ⟨1/2, Real.sqrt (c-1/4), 0, 0⟩
    have hq : q*(1-q) = (c : Quaternion ℝ) := by
      ext <;> simp [q] <;> nlinarith [Real.sq_sqrt (sub_nonneg.mpr hc)]
    constructor
    · exact ⟨q,root _ hq,by change (1:ℝ)/2 = 1-w; rw [hw]; norm_num⟩
    · intro z hz
      have he := (spectral_R_iff_norm N A hA hδ).2 hsmall z hz
      change z.re ≤ 1-w
      rw [he,hw]
      norm_num
  · obtain ⟨hw0,hw2,hwprod⟩ := spectralWidthFromBound_spec N M hδ (lt_of_not_ge hsmall)
    change 0<w at hw0
    change w<1/2 at hw2
    change w*(1-w)=c at hwprod
    let x := 1-w
    have hx : x*(1-x) = c := by dsimp [x]; nlinarith [hwprod]
    have hq : (x : Quaternion ℝ) * (1-(x : Quaternion ℝ)) = (c : Quaternion ℝ) := by
      simpa only [Quaternion.coe_mul, Quaternion.coe_sub, Quaternion.coe_one] using
        congrArg (fun y : ℝ => (y : Quaternion ℝ)) hx
    refine ⟨⟨(x:Quaternion ℝ),root _ hq,rfl⟩,?_⟩
    have bound := (eigenvalue_bound_iff_parameter (spectralScale N) M (w*(1-w)) hδ hM.ne'
      (mul_pos hw0 (by linarith))).2 hwprod.le
    rw [abs_of_pos hM] at bound
    have free := (spectral_zeroFree_iff_norm N A hA hδ w hw0 hw2).2 bound
    intro z hz
    exact le_of_not_gt (fun hgt => free z hgt hz)

/-- Nonvanishing of the original Hardy operator follows by testing the compression
at cutoff log N, strictly past the sharp vanishing threshold log (N/2). -/
theorem original_residualOperator_ne_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {a : ℝ} (ha0 : 0 < a) (ha : a < beta) : residualOperator ha N ≠ 0 := by
  intro hz
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have bad := (original_residual_half_line_zero_iff (c:=Real.log N) hN ha0 ha).1
    (by simp [hz])
  rw [Real.exp_log hn] at bad
  linarith

/-- For every real proposed width, including the critical endpoint, the open strip
is zero-free exactly up to the original norm's width. A zero lies on its boundary. -/
theorem original_zeroFree_exact_width {N : ℕ} [NeZero N] (hN : 4≤N) {a : ℝ}
    (ha0 : 0<a) (ha : a<beta) :
    let A := residualOperator ha N
    let w := spectralWidthFromBound N ‖A‖
    (∃ q : Quaternion ℝ, spectralQuaternion N A q = 0 ∧ q.re = 1-w) ∧
      ∀ η : ℝ, SpectralZeroFree N a ha η ↔ η ≤ w := by
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have δ := spectralScale_pos N (by positivity) (ConditionalGoldbach.singularSeries_pos N)
    (Real.log_pos hn)
  have spec := residualOperator_has_spectral_data_at a N ha0 hN (GoldbachSpectral435.Unconditional.local_GRH N) ha
  obtain ⟨⟨q,hq,eq⟩,ub⟩ := spectral_rightmost_zero N _ spec
    (original_residualOperator_ne_zero hN ha0 ha) δ
  refine ⟨⟨q,hq,eq⟩,fun η => ⟨fun hf => le_of_not_gt fun gt => hf q (by linarith) hq,?_⟩⟩
  intro hη z hz he
  have := ub z he
  linarith

/-- The open half-width strip is equivalent to the critical-line assertion. -/
theorem original_half_width_iff_critical (N : ℕ) [NeZero N] {a : ℝ} (ha : a<beta) :
    SpectralZeroFree N a ha (1/2) ↔ SpectralR N a ha := by
  constructor
  · intro hf q hq
    have bound (z : Quaternion ℝ) (hz : spectralQuaternion N (residualOperator ha N) z = 0) :
        z.re ≤ 1/2 := by
      apply le_of_not_gt
      intro hgt
      exact hf z (by linarith) hz
    have h₁ := bound q hq
    have h₂ := bound (1-q) ((spectralQuaternion_one_sub N _ q).trans hq)
    simp only [Quaternion.re_sub, Quaternion.re_one] at h₂
    linarith
  · intro hc q hq he
    have := hc q he
    linarith

end BandCollapse
