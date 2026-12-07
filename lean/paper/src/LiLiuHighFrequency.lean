import LiLiuBandThreshold
import SectionSevenNormEquality

/-! # Testing Li–Liu's width condition on the orthogonal complement of its exact band -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

/-- For a self-adjoint map whose compression to H is zero, testing it on
the orthogonal complement controls its full norm within a factor of two.
The image is measured in the whole Hilbert space, retaining the mixed block. -/
theorem norm_bounds_of_zero_compression {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : Submodule ℂ E) [CompleteSpace H]
    (A : E →L[ℂ] E) (hs : IsSelfAdjoint A)
    (hzero : H.orthogonalProjectionOnto.comp (A.comp H.subtypeL) = 0) :
    ‖A * Hᗮ.starProjection‖ ≤ ‖A‖ ∧ ‖A‖ ≤ 2*‖A * Hᗮ.starProjection‖ := by
  let P := H.starProjection
  let Q := Hᗮ.starProjection
  have hpq : Q = 1 - P := H.starProjection_orthogonal
  have hpap : P*A*P=0 := by
    ext x
    exact congrArg (fun f : H →L[ℂ] H => ((f (H.orthogonalProjectionOnto x) : H) : E)) hzero
  have blocks : A = A*Q + Q*A*P := by
    rw [hpq]
    noncomm_ring [hpap]
  have hadj : ‖Q*A‖ = ‖A*Q‖ := by
    have heq : star (A*Q)=Q*A := by rw [star_mul,hs.star_eq,(isSelfAdjoint_starProjection Hᗮ).star_eq]
    rw [← heq, norm_star]
  have low := H.starProjection_norm_le
  have high := Hᗮ.starProjection_norm_le
  constructor
  · exact (norm_mul_le A Q).trans ((mul_le_mul_of_nonneg_left high (norm_nonneg A)).trans_eq (mul_one _))
  · change ‖A‖ ≤ 2*‖A*Q‖
    calc
      ‖A‖ = ‖A*Q + Q*A*P‖ := congrArg norm blocks
      _ ≤ ‖A*Q‖ + ‖Q*A*P‖ := norm_add_le _ _
      _ ≤ ‖A*Q‖ + ‖Q*A‖ := add_le_add_right
        ((norm_mul_le (Q*A) P).trans (mul_le_of_le_one_right (norm_nonneg _) low)) _
      _ = _ := by rw [hadj]; ring

/-- Norm of the original residual operator on inputs perpendicular to the
closed Hardy band with exp(Ξ)=N/2. Both frequency regions of the output count. -/
def originalHighFrequencyNorm {N : ℕ} [NeZero N] {a : ℝ} (ha : a<beta) : ℝ :=
  ‖residualOperator ha N * (originalHardyFourierBand ha (Real.log ((N:ℝ)/2)))ᗮ.starProjection‖

theorem original_norm_bounds_high_frequency {N : ℕ} [NeZero N] (hN : 4≤N) {a : ℝ}
    (ha0 : 0<a) (ha : a<beta) :
    originalHighFrequencyNorm (N:=N) ha ≤ ‖residualOperator ha N‖ ∧
      ‖residualOperator ha N‖ ≤ 2*originalHighFrequencyNorm (N:=N) ha := by
  have hNr : (4:ℝ)≤N := by exact_mod_cast hN
  have comp := (original_residual_compression_zero_iff_half hN ha0 ha
    (Real.log_nonneg (by linarith : 1≤(N:ℝ)/2))).mpr (by rw [Real.exp_log (by positivity)])
  have spec := residualOperator_spec_at a N ha0 hN (GoldbachSpectral435.Unconditional.local_GRH N) ha
  exact norm_bounds_of_zero_compression _ _ spec.2.2.2.1 comp

theorem original_alpha_lt_beta_of_log {N : ℕ} (hg : 8<Real.log (N:ℝ)) : alpha N<beta :=
  one_div_lt_one_div_of_lt (by norm_num) hg

/-- A single width works for Li–Liu's original hypothesis exactly when
the residual maps the unit balls of the high-frequency subspaces to
o(singularSeries N), along all sufficiently large even moduli. -/
theorem liLiu_some_S_iff_high_frequency_decay :
    (∃ h, HypothesisS h) ↔ ∀ ε : ℝ, 0<ε → EvenEventually (fun N => ∀ [NeZero N]
      (hg : 8<Real.log (N:ℝ)), originalHighFrequencyNorm (N:=N) (original_alpha_lt_beta_of_log hg) ≤
        ε*ConditionalGoldbach.singularSeries N) := by
  rw [liLiu_some_S_iff_sectionSeven_norm_decay]
  constructor
  · intro dec ε ep
    obtain ⟨L,hL⟩ := dec ε ep
    refine ⟨max L 4,fun N hN even inst hg => ?_⟩
    have four := (le_max_right L 4).trans hN
    have h := hL N ((le_max_left L 4).trans hN) even inst hg
    rw [sectionSevenOperatorNorm_eq_original four hg,singularSeries_eq_original] at h
    have bounds := original_norm_bounds_high_frequency four
      (a:=alpha N) (one_div_pos.mpr (by linarith)) (original_alpha_lt_beta_of_log hg)
    exact bounds.1.trans h
  · intro dec ε ep
    obtain ⟨L,hL⟩ := dec (ε/2) (by positivity)
    refine ⟨max L 4,fun N hN even inst hg => ?_⟩
    have four := (le_max_right L 4).trans hN
    have h := hL N ((le_max_left L 4).trans hN) even (hg:=hg)
    have bounds := original_norm_bounds_high_frequency four
      (a:=alpha N) (one_div_pos.mpr (by linarith)) (original_alpha_lt_beta_of_log hg)
    rw [sectionSevenOperatorNorm_eq_original four hg,singularSeries_eq_original]
    linarith [bounds.2]

/-- The restricted norm can be certified by testing Hardy vectors directly,
using only vectors perpendicular to the exact zero-compression band. -/
theorem originalHighFrequencyNorm_le_iff {N : ℕ} [NeZero N] {a : ℝ} (ha : a<beta)
    {C : ℝ} (hC : 0≤C) :
    originalHighFrequencyNorm (N:=N) ha ≤ C ↔ ∀ v ∈ (originalHardyFourierBand ha (Real.log ((N:ℝ)/2)))ᗮ,
      ‖residualOperator ha N v‖ ≤ C*‖v‖ := by
  let H := (originalHardyFourierBand ha (Real.log ((N:ℝ)/2)))ᗮ
  let A := residualOperator ha N
  change ‖A*H.starProjection‖ ≤ C ↔ ∀ v∈H, ‖A v‖≤C*‖v‖
  constructor
  · intro h v hv
    have result := (A*H.starProjection).le_opNorm v
    change ‖A (H.starProjection v)‖ ≤ _ at result
    rw [Submodule.starProjection_eq_self_iff.mpr hv] at result
    exact result.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    exact (h (H.starProjection v) (H.starProjection_apply_mem v)).trans
      (mul_le_mul_of_nonneg_left (H.norm_starProjection_apply_le v) hC)

/-- Equivalent pointwise criterion on every sufficiently large even modulus,
with one threshold uniform over all test vectors for the chosen precision. -/
theorem liLiu_some_S_iff_high_frequency_tests :
    (∃ h, HypothesisS h) ↔ ∀ ε : ℝ, 0<ε → EvenEventually (fun N => ∀ [NeZero N]
      (hg : 8<Real.log (N:ℝ)), ∀ v ∈ (originalHardyFourierBand (original_alpha_lt_beta_of_log hg)
        (Real.log ((N:ℝ)/2)))ᗮ, ‖residualOperator (original_alpha_lt_beta_of_log hg) N v‖ ≤
          (ε*ConditionalGoldbach.singularSeries N)*‖v‖) := by
  rw [liLiu_some_S_iff_high_frequency_decay]
  have iffAt (ε : ℝ) (ep : 0<ε) (N : ℕ) [NeZero N] (hg : 8<Real.log (N:ℝ)) :=
    originalHighFrequencyNorm_le_iff (N:=N) (original_alpha_lt_beta_of_log hg)
      (mul_nonneg ep.le (ConditionalGoldbach.singularSeries_pos N).le)
  constructor
  · intro decay ε ep
    obtain ⟨L,h⟩ := decay ε ep
    exact ⟨L,fun N hn even _ hg => (iffAt ε ep N hg).mp (h N hn even hg)⟩
  · intro tests ε ep
    obtain ⟨L,h⟩ := tests ε ep
    exact ⟨L,fun N hn even _ hg => (iffAt ε ep N hg).mpr (h N hn even hg)⟩

end BandCollapse
