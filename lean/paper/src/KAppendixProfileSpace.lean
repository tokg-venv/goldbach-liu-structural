/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendix

/-! # Continuity and smooth approximation of the L² band profiles -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

private abbrev ProfileL2 := Lp ℂ 2 (volume : Measure ℝ)

private def lineTest (Ξ b σ : ℝ) : ℝ → ℂ :=
  (Set.Ioc (-Ξ) b).indicator (fun ξ => (Real.exp ((1+2*σ)*ξ) : ℂ))

private theorem memLp_lineTest (Ξ b σ : ℝ) : MemLp (lineTest Ξ b σ) 2 := by
  let s := Set.Icc (-Ξ) b
  have hc : HasCompactSupport (lineTest Ξ b σ) := HasCompactSupport.intro
    (K := s) isCompact_Icc (fun _ h => Set.indicator_of_notMem (fun m => h ⟨m.1.le,m.2⟩) _)
  have hm : Measurable (lineTest Ξ b σ) := Measurable.indicator (by fun_prop) measurableSet_Ioc
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun ξ : ℝ => Real.exp ((1+2*σ)*ξ)) s by fun_prop)
  apply hc.memLp_of_bound hm.aestronglyMeasurable (max C 0) (ae_of_all _ ?_)
  intro t
  by_cases ht : t ∈ Set.Ioc (-Ξ) b
  · simp only [lineTest,Set.indicator_of_mem ht, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hC ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩).trans (le_max_left _ _)
  · simp [lineTest,Set.indicator_of_notMem ht]

private def primitiveCLM (Ξ b σ : ℝ) : ProfileL2 →L[ℂ] ℂ :=
  innerSL ℂ ((memLp_lineTest Ξ b σ).toLp _)

private theorem primitiveCLM_eq (Ξ b σ : ℝ) (hb : -Ξ ≤ b) (f : ProfileL2) :
    primitiveCLM Ξ b σ f = ∫ ξ in (-Ξ)..b, f ξ * (Real.exp ((1+2*σ)*ξ) : ℂ) := by
  unfold primitiveCLM
  rw [innerSL_apply_apply, L2.inner_def, intervalIntegral.integral_of_le hb, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(memLp_lineTest Ξ b σ).coeFn_toLp] with t ht
  rw [RCLike.inner_apply, ht]
  by_cases hm : t ∈ Set.Ioc (-Ξ) b
  · simp only [lineTest,Set.indicator_of_mem hm,Complex.conj_ofReal]
  · simp only [lineTest,Set.indicator_of_notMem hm,map_zero,mul_zero]

private theorem norm_primitive_le (Ξ b σ : ℝ) (hb : b ≤ Ξ) (f : ProfileL2) :
    ‖primitiveCLM Ξ b σ f‖ ≤ ‖(memLp_lineTest Ξ Ξ σ).toLp _‖ * ‖f‖ := by
  rw [primitiveCLM, innerSL_apply_apply]
  apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
  gcongr
  rw [Lp.norm_toLp, Lp.norm_toLp]
  apply ENNReal.toReal_mono (memLp_lineTest Ξ Ξ σ).eLpNorm_ne_top
  apply eLpNorm_mono (memLp_lineTest Ξ b σ).aestronglyMeasurable
  intro t
  by_cases ht : t ∈ Set.Ioc (-Ξ) b
  · simp [lineTest,ht,show t ∈ Set.Ioc (-Ξ) Ξ from ⟨ht.1,ht.2.trans hb⟩]
  · simp [lineTest,ht]

private def primitiveEnd (Ξ x : ℝ) : ℝ := max (-Ξ) (-Real.log (max x (Real.exp (-Ξ))))

private theorem primitiveEnd_le {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (x : ℝ) : primitiveEnd Ξ x ≤ Ξ := by
  apply max_le (by linarith)
  have h := Real.log_le_log (Real.exp_pos _) (le_max_right x (Real.exp (-Ξ)))
  rw [Real.log_exp] at h
  linarith

private theorem weightedLplus_eq_clm (Ξ α β x : ℝ) (f : ProfileL2) :
    weightedLplus Ξ α β f x = (Real.sqrt (2*Real.pi) : ℂ) * (Real.sqrt x : ℂ) *
      ∑ σ ∈ ({α, β} : Finset ℝ), primitiveCLM Ξ (primitiveEnd Ξ x) σ f := by
  simp only [weightedLplus, primitiveCLM_eq _ _ _ (le_max_left _ _), primitiveEnd]

private theorem continuous_weightedLplus_profile (Ξ α β x : ℝ) :
    Continuous (fun f : ProfileL2 => weightedLplus Ξ α β f x) := by
  simp_rw [weightedLplus_eq_clm]
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ => (primitiveCLM Ξ (primitiveEnd Ξ x) σ).continuous)

private theorem continuous_weightedLplus_L2_scale (Ξ α β : ℝ) (f : ProfileL2) :
    Continuous (weightedLplus Ξ α β f) := by
  have hu : Continuous (primitiveEnd Ξ) := by
    unfold primitiveEnd
    refine continuous_const.max (((continuous_id.max continuous_const).log ?_).neg)
    intro x
    exact ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'
  have hprim (σ : ℝ) : Continuous (fun y : ℝ =>
        ∫ ξ in (-Ξ)..y, f ξ * (Real.exp ((1+2*σ)*ξ) : ℂ)) := by
    apply intervalIntegral.continuous_primitive
    intro a b
    apply IntervalIntegrable.mul_continuousOn _ (by fun_prop)
    exact (intervalIntegrable_iff').2
      (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc)
  unfold weightedLplus
  exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).mul
    (continuous_finsetSum _ fun σ _ => (hprim σ).comp hu)

private theorem norm_weightedLplus_le_L2 {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (α β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ProfileL2) (x : ℝ), ‖weightedLplus Ξ α β f x‖ ≤ C*‖f‖ := by
  let D := ∑ σ ∈ ({α,β}:Finset ℝ), ‖(memLp_lineTest Ξ Ξ σ).toLp _‖
  refine ⟨Real.sqrt (2*Real.pi)*Real.sqrt (Real.exp Ξ)*D, by dsimp [D]; positivity, fun f x => ?_⟩
  by_cases hx : Real.exp Ξ ≤ x
  · rw [weightedLplus_eq_zero_of_exp_le hΞ hx,norm_zero]
    dsimp [D]; positivity
  rw [weightedLplus_eq_clm, norm_mul,norm_mul]
  simp only [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsum : ‖∑ σ ∈ ({α,β}:Finset ℝ), primitiveCLM Ξ (primitiveEnd Ξ x) σ f‖ ≤ D*‖f‖ := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun σ _ => norm_primitive_le _ _ _ (primitiveEnd_le hΞ _) _)
  calc
    _ ≤ Real.sqrt (2*Real.pi)*Real.sqrt (Real.exp Ξ)*(D*‖f‖) := by
      gcongr
      exact (le_of_not_ge hx)
    _ = _ := by ring


private theorem continuous_profile_pairing {Ξ α β : ℝ} (hΞ : 0 ≤ Ξ) {T : ℝ → ℝ} (hT : Continuous T) :
    Continuous (fun f : ProfileL2 => ∫ x, starRingEnd ℂ (weightedLplus Ξ α β f x) *
      weightedLplus Ξ α β f (T x)) := by
  obtain ⟨C,hC,hbound⟩ := norm_weightedLplus_le_L2 hΞ α β
  apply continuous_iff_continuousAt.mpr
  intro f
  let R := ‖f‖+1
  let S := Set.Icc (0:ℝ) (Real.exp Ξ)
  apply tendsto_integral_filter_of_dominated_convergence
    (S.indicator (fun _ => (C*R)^2))
  · exact Eventually.of_forall fun g => ((Complex.continuous_conj.comp (continuous_weightedLplus_L2_scale _ _ _ g)).mul
      ((continuous_weightedLplus_L2_scale _ _ _ g).comp hT)).aestronglyMeasurable
  · have hloc : ∀ᶠ (g : ProfileL2) in 𝓝 f, ‖g‖ < R :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by dsimp [R]; linarith)
    filter_upwards [hloc] with g hg
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, norm_mul, RCLike.norm_conj, sq]
      apply mul_le_mul ((hbound _ _).trans (mul_le_mul_of_nonneg_left hg.le hC))
        ((hbound _ _).trans (mul_le_mul_of_nonneg_left hg.le hC)) (norm_nonneg _)
      exact mul_nonneg hC ((norm_nonneg _).trans hg.le)
    · rw [Set.indicator_of_notMem hx]
      have hz : weightedLplus Ξ α β g x = 0 := by
        by_cases hx' : x ≤ 0
        · exact weightedLplus_eq_zero_of_nonpos hx'
        · exact weightedLplus_eq_zero_of_exp_le hΞ (le_of_not_ge fun he => hx ⟨(lt_of_not_ge hx').le,he⟩)
      simp [hz]
  · exact (integrableOn_const (s := S) (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  · exact ae_of_all _ fun x => ((Complex.continuous_conj.comp (continuous_weightedLplus_profile _ _ _ x)).mul
      (continuous_weightedLplus_profile _ _ _ (T x))).continuousAt

/-- For every nonnegative scale the concrete Appendix K form is continuous
in the L² topology of its angular-frequency profile, without smoothness. -/
theorem continuous_Fh_L2 {Ξ A : ℝ} (hΞ : 0 ≤ Ξ) (hA : 0 ≤ A) (α β : ℝ) :
    Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) => Fh Ξ α β f A) := by
  simp only [Fh, I1_eq_integral_weightedLplus hA, I3_eq_integral_weightedLplus]
  exact (continuous_const.mul (Complex.continuous_re.comp
    (continuous_profile_pairing hΞ (continuous_id.add continuous_const)))).sub
    (Complex.continuous_re.comp (continuous_profile_pairing hΞ (continuous_const.sub continuous_id)))

/-- Continuity of the finite singular-series expression on the entire L² profile space. -/
theorem continuous_K_closed_series_L2 {N : ℕ} [NeZero N] {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (α β : ℝ) :
    Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) => ∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) *
      (Fh Ξ α β f ((k+1)*N) : ℂ)) := by
  let n := ⌈2*Real.exp Ξ⌉₊
  have ht (f : ProfileL2) : (∑' k : ℕ, (singularSeries ((k+1)*N) : ℂ) * (Fh Ξ α β f ((k+1)*N) : ℂ)) =
      ∑ k ∈ Finset.range n, (singularSeries ((k+1)*N) : ℂ) * (Fh Ξ α β f ((k+1)*N) : ℂ) := by
    apply tsum_eq_sum
    intro k hk
    have hkn : n ≤ k := by simpa using hk
    have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hle : k ≤ (k+1)*N := (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hn)
    have hi : 2*Real.exp Ξ ≤ (((k+1)*N : ℕ):ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hkn.trans hle)
    push_cast at hi
    simp [Fh_eq_zero_of_exp_le hΞ hi]
  simp_rw [ht]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_Fh_L2 hΞ (by positivity) α β))


/-- Changing the representative on a null set leaves the physical scale form fixed. -/
theorem Fh_congr_ae {Ξ α β A : ℝ} {f g : ℝ → ℂ} (hA : 0 ≤ A) (he : f =ᵐ[volume] g) :
    Fh Ξ α β f A = Fh Ξ α β g A := by
  have hw (x : ℝ) : weightedLplus Ξ α β f x = weightedLplus Ξ α β g x := by
    unfold weightedLplus
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with t ht using fun _ => by rw [ht]
  simp only [Fh, I1_eq_integral_weightedLplus hA, I3_eq_integral_weightedLplus, hw]

/-- L² classes admitting a smooth compactly supported representative in the fixed band. -/
private def smoothProfiles (Ξ : ℝ) : Submodule ℂ ProfileL2 where
  carrier := {f | ∃ g : ℝ → ℂ, AppendixProfile Ξ g ∧ f =ᵐ[volume] g}
  zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, fun _ _ => rfl⟩, Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro f g ⟨f',hf,he⟩ ⟨g',hg,he'⟩
    refine ⟨f'+g', ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact, fun t ht => by
      simp [hf.support _ ht, hg.support _ ht]⟩, ?_⟩
    filter_upwards [Lp.coeFn_add f g, he, he'] with t ht ht' ht''
    simpa [ht',ht''] using ht
  smul_mem' := by
    rintro c f ⟨f',hf,he⟩
    refine ⟨c • f', ⟨contDiff_const.smul hf.smooth, hf.compact.smul_left, fun t ht => by
      simp [hf.support _ ht]⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, he] with t ht ht'
    simpa [ht'] using ht

/-- Smooth profiles in the same band are dense in all L² profiles supported
there. The proof tests the orthogonal complement on the interior; both
endpoints have zero Lebesgue measure, also for a zero-width band. -/
theorem mem_closure_smoothProfiles {Ξ : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ))
    (hs : ∀ᵐ x ∂volume, Ξ < |x| → f x = 0) :
    f ∈ closure {g : Lp ℂ 2 (volume : Measure ℝ) | ∃ φ : ℝ → ℂ, AppendixProfile Ξ φ ∧ g =ᵐ[volume] φ} := by
  change f ∈ closure ((smoothProfiles Ξ : Submodule ℂ ProfileL2) : Set ProfileL2)
  rw [← Submodule.topologicalClosure_coe]
  change f ∈ (smoothProfiles Ξ).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).2
  intro g hg
  have hz : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-Ξ) Ξ → g x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp g).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro w hw hc hs'
    let W := fun x => (w x : ℂ)
    have hW : ContDiff ℝ (⊤ : ℕ∞) W := Complex.ofRealCLM.contDiff.comp hw
    have hWc : HasCompactSupport W := hc.comp_left (show Complex.ofReal 0 = 0 by rfl)
    have hW2 := hW.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hWc
    have hp : AppendixProfile Ξ W := ⟨hW,hWc,fun x hx => by
      have hzero : w x = 0 := by
        by_contra hn
        have hi := hs' (subset_tsupport w (Function.mem_support.mpr hn))
        exact (not_le.mpr hx) (abs_le.mpr ⟨hi.1.le,hi.2.le⟩)
      simp [W,hzero]⟩
    have hi := ((smoothProfiles Ξ).mem_orthogonal g).1 hg (hW2.toLp _)
      (show hW2.toLp _ ∈ smoothProfiles Ξ from ⟨W,hp,hW2.coeFn_toLp⟩)
    rw [L2.inner_def] at hi
    rw [← hi]
    apply integral_congr_ae
    filter_upwards [hW2.coeFn_toLp] with x hx
    rw [RCLike.inner_apply,hx]
    simp [W,Complex.real_smul,mul_comm]
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hz,hs,volume.ae_ne (-Ξ),volume.ae_ne Ξ] with x hzero hf hl hr
  by_cases hx : Ξ < |x|
  · simp [hf hx]
  · have h := abs_le.mp (le_of_not_gt hx)
    simp [hzero ⟨lt_of_le_of_ne h.1 hl.symm,lt_of_le_of_ne h.2 hr⟩]

end BandCollapse
