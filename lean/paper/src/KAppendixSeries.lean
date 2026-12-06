/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixLimit
import KAppendixVariation

/-! # The unregularised eta-scale identity (Appendix K, Lemma A) -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace BandCollapse

/-- The inner Dirichlet sum at one dyadic level, with Abel parameter ε. -/
def etaScaleInner (N : ℕ) (ε Ξ α β : ℝ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∑' l : ℕ, cCoeffAbel ε N (l+1) * (Fh Ξ α β f (etaScale N j l) : ℂ)

private theorem scale_profile_tail {N m : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hm : 2 * Real.exp Ξ ≤ m) (j l : ℕ)
    (hl : m * 2^(j+1) ≤ l) : Fh Ξ α β f (etaScale N j l) = 0 := by
  apply Fh_eq_zero_of_exp_le hΞ
  apply hm.trans
  unfold etaScale
  apply (le_div_iff₀ (by positivity)).mpr
  have hl' : (m : ℝ)*2^(j+1) ≤ (l : ℝ) := by exact_mod_cast hl
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- A common finite cutoff at any fixed dyadic level, including zero damping. -/
theorem etaScaleInner_eq_sum {N m : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hm : 2 * Real.exp Ξ ≤ m) (ε : ℝ) (j : ℕ) :
    etaScaleInner N ε Ξ α β f j =
      ∑ l ∈ Finset.range (m * 2^(j+1)+1), cCoeffAbel ε N (l+1) *
        (Fh Ξ α β f (etaScale N j l) : ℂ) := by
  apply tsum_eq_sum
  intro l hl
  simp only [Finset.mem_range, not_lt] at hl
  rw [scale_profile_tail hN hΞ hm j l (by omega), Complex.ofReal_zero, mul_zero]

private theorem etaScaleInner_le {N m : ℕ} {Ξ α β ε V : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hm : 2 * Real.exp Ξ ≤ m) (hε : 0 ≤ ε)
    (hV : ∀ (x : ℕ → ℝ), (∀ k, 0 ≤ x k) → Monotone x → ∀ n,
      (∑ k ∈ Finset.range n, |Fh Ξ α β f (x (k+1)) - Fh Ξ α β f (x k)|) ≤ V)
    (j : ℕ) : ‖etaScaleInner N ε Ξ α β f j‖ ≤ BsumR N (m * 2^(j+1)) * V := by
  let L := m * 2^(j+1)
  let a := fun i : ℕ => cCoeffAbel ε N (i+1)
  let g := fun i : ℕ => (Fh Ξ α β f (etaScale N j i) : ℂ)
  have hlast : g L = 0 := by simp only [g, scale_profile_tail hN hΞ hm j L le_rfl, Complex.ofReal_zero]
  have hparts := Finset.sum_range_by_parts' a g (L+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel, hlast, mul_zero, zero_sub] at hparts
  have hpsum (k : ℕ) (hk : k ∈ Finset.range L) :
      ‖∑ i ∈ Finset.range (k+1), a i‖ ≤ BsumR N L := by
    have h := cCoeffAbel_partial_sum_le hε N (k+1)
    rw [Finset.sum_range_succ'] at h
    simp only [show cCoeffAbel ε N 0 = 0 by simp [cCoeffAbel], add_zero] at h
    exact h.trans (BsumR_mono (Finset.mem_range.mp hk))
  have hB : 0 ≤ BsumR N L := Finset.sum_nonneg fun i _ => PNcoeffR_nonneg N i
  have hx (k : ℕ) : 0 ≤ etaScale N j k := (etaScale_pos hN j k).le
  have hmono : Monotone (etaScale N j) := by
    intro k l hkl
    dsimp only [etaScale]
    gcongr
  rw [etaScaleInner_eq_sum hN hΞ hm ε j]
  change ‖∑ i ∈ Finset.range (L+1), a i * g i‖ ≤ _
  rw [hparts, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range L, BsumR N L * ‖g (k+1) - g k‖ := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hpsum k hk) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
        hV _ hx hmono L

private theorem dyadic_Bsum_bound (N m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, BsumR N (m*2^(j+1)) ≤ D * (j+1 : ℝ)^3 := by
  obtain ⟨C, hC, h⟩ := BsummatoryPolylog_proof N
  let A := 1 + Real.log ((m : ℝ)+1)
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.log_nonneg (show 1 ≤ (m : ℝ)+1 by simp)]
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C * (A + Real.log 2)^3, by positivity, fun j => ?_⟩
  refine (h _).trans ?_
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (Real.log_nonneg ?_) ?_
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (by simp)
  · push_cast
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have ht : (1 : ℝ) ≤ 2^(j+1) := one_le_pow₀ (by norm_num)
    have hb : (m : ℝ)*2^(j+1)+1 ≤ ((m : ℝ)+1)*2^(j+1) := by linarith
    have hlog := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    have hj : 0 ≤ A * (j : ℝ) := by positivity
    dsimp [A] at *
    nlinarith

/-- Uniform summable majorant for the dyadic levels throughout Abel regularisation. -/
theorem etaScale_summable_majorant {N : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ {ε ρ : ℝ}, 0 ≤ ε → 0 ≤ ρ → ρ ≤ 1 → ∀ j,
      ‖(etaScaleWeight ρ j : ℂ) * etaScaleInner N ε Ξ α β f j‖ ≤ b j := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * Real.exp Ξ)
  obtain ⟨V, hV, hvar⟩ := Fh_variation_bound (α := α) (β := β) hΞ hf
  obtain ⟨D, hD, hpoly⟩ := dyadic_Bsum_bound N m
  let b := fun j : ℕ => D*V*((j+1 : ℝ)^3*(1/2 : ℝ)^(j+1))
  have hs := summable_pow_mul_geometric_of_norm_lt_one 3 (r := (1/2 : ℝ)) (by norm_num)
  refine ⟨b, ?_, ?_⟩
  · simpa only [b, Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).2 hs).mul_left (D*V)
  · intro ε ρ hε hρ hρ' j
    have hwt : ‖(etaScaleWeight ρ j : ℂ)‖ ≤ (1/2 : ℝ)^(j+1) := by
      rw [etaScaleWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, one_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hρ hρ') (by positivity)
    rw [norm_mul]
    calc
      _ ≤ (1/2 : ℝ)^(j+1) * (BsumR N (m*2^(j+1)) * V) := by
        exact mul_le_mul hwt (etaScaleInner_le hN hΞ hm hε hvar j) (norm_nonneg _) (by positivity)
      _ ≤ (1/2 : ℝ)^(j+1) * ((D*(j+1 : ℝ)^3)*V) := by gcongr; exact hpoly j
      _ = _ := by dsimp only [b]; ring

/-- Absolute convergence of the outer series in the original eta coefficients. -/
theorem summable_norm_etaScale_levels {N : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    Summable (fun j => ‖(etaScaleWeight 1 j : ℂ) * ∑' l : ℕ, cCoeff N (l+1) *
      (Fh Ξ α β f (etaScale N j l) : ℂ)‖) := by
  obtain ⟨b, hb, hbound⟩ := etaScale_summable_majorant (α := α) (β := β) hN hΞ hf
  apply hb.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  simpa only [etaScaleInner, cCoeffAbel, etaAbelCoeff, zero_mul, neg_zero,
    Real.exp_zero, Complex.ofReal_one, mul_one, cCoeff] using
    hbound (ε := 0) le_rfl zero_le_one le_rfl j

private theorem etaScaleInner_continuous {N : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (j : ℕ) : Continuous (fun ε => etaScaleInner N ε Ξ α β f j) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * Real.exp Ξ)
  simp only [etaScaleInner_eq_sum hN hΞ hm, cCoeffAbel, etaAbelCoeff]
  fun_prop

/-- The iterated sum converges to its undamped value along every joint approach. -/
theorem etaScale_series_tendsto {N : ℕ} {Ξ α β : ℝ} {f : ℝ → ℂ}
    (hN : 0 < N) (hΞ : 0 ≤ Ξ) (hf : AppendixProfile Ξ f) :
    Tendsto (fun p : ℝ × ℝ => ∑' j, (etaScaleWeight p.2 j : ℂ) * etaScaleInner N p.1 Ξ α β f j)
      etaScaleLimit (𝓝 (∑' j, (etaScaleWeight 1 j : ℂ) * etaScaleInner N 0 Ξ α β f j)) := by
  obtain ⟨b, hb, hbound⟩ := etaScale_summable_majorant (α := α) (β := β) hN hΞ hf
  apply tendsto_tsum_of_dominated_convergence hb
  · intro j
    have hc : Continuous (fun p : ℝ × ℝ => (etaScaleWeight p.2 j : ℂ) * etaScaleInner N p.1 Ξ α β f j) := by
      apply Continuous.mul
      · unfold etaScaleWeight
        fun_prop
      · exact (etaScaleInner_continuous hN hΞ j).comp continuous_fst
    exact hc.continuousAt.continuousWithinAt
  · have hp : ∀ᶠ p in etaScaleLimit, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := eventually_mem_nhdsWithin
    exact hp.mono fun p h => hbound h.1.le h.2.1 h.2.2

/-- Negating a kernel negates its quadratic form. -/
theorem TquadFormKernel_neg (U : ℂ → ℂ → ℂ) (α β : ℝ) (h : ContourFun) :
    TquadFormKernel (fun s z => -(U s z)) α β h = -TquadFormKernel U α β h := by
  simp only [TquadFormKernel, TapplyKernel, neg_mul, integral_neg, ← neg_add, map_neg]

private instance : etaScaleLimit.NeBot := by
  rw [etaScaleLimit, nhdsWithin_prod_eq, nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
  infer_instance

/-- The dyadic eta-scale identity for the signed continued K block. -/
theorem KquadFormBlockC_eq_etaScale {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) :
    KquadFormBlockC N α β h = (singularSeries N : ℂ) * ∑' j,
      (etaScaleWeight 1 j : ℂ) * ∑' l : ℕ, cCoeff N (l+1) *
        (Fh Ξ α β (appendixProfileOfDensity Ψ) (etaScale N j l) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hs := (etaScale_series_tendsto (α := α) (β := β) hN B.nonnegXi
    (appendixProfile_of_appendixBand B)).const_mul (singularSeries N : ℂ)
  have hc := etaScaleContour_quadForm_tendsto (N := N) B hα hβ hα' hβ'
  have he : (fun p : ℝ × ℝ => TquadFormKernel (etaScaleContourKernel N p.1 p.2) α β h) =ᶠ[etaScaleLimit]
      (fun p => (singularSeries N : ℂ) * ∑' j, (etaScaleWeight p.2 j : ℂ) *
        etaScaleInner N p.1 Ξ α β (appendixProfileOfDensity Ψ) j) := by
    have hp : ∀ᶠ p in etaScaleLimit, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := eventually_mem_nhdsWithin
    filter_upwards [hp] with p hp
    change TquadFormKernel (fun s z => etaScaleContourKernel N p.1 p.2 s z) α β h = _
    simp only [etaScaleContourKernel, neg_div, TquadFormKernel_neg,
      etaScaleKernel_quadForm_eq_iterated B hα hβ hα' hβ' hab hN hp.1 hp.2.1 hp.2.2,
      neg_mul, neg_neg, etaScaleInner]
  have hid := tendsto_nhds_unique (hc.congr' he) hs
  simpa only [etaScaleInner, cCoeffAbel, etaAbelCoeff, zero_mul, neg_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one, cCoeff] using hid

/-- Appendix K, Lemma A, in the unsigned paper convention for the continued kernel. -/
theorem KNc_quadForm_eq_etaScale {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β) :
    TquadFormKernel (fun s z => KNc N s (starRingEnd ℂ z) / ((1+s)*(1+starRingEnd ℂ z))) α β h =
      -(singularSeries N : ℂ) * ∑' j, (etaScaleWeight 1 j : ℂ) * ∑' l : ℕ, cCoeff N (l+1) *
        (Fh Ξ α β (appendixProfileOfDensity Ψ) (etaScale N j l) : ℂ) := by
  have H := KquadFormBlockC_eq_etaScale (N := N) B hα hβ hα' hβ' hab
  simp only [KquadFormBlockC, KkernelC, neg_div, TquadFormKernel_neg] at H
  rw [neg_mul, ← H, neg_neg]

/-- Retaining the dyadic damping and removing the Abel damping in the unsigned quadratic form. -/
theorem etaScaleKernel_quadForm_zero_abel {N : ℕ} [NeZero N] {α β Ξ ρ : ℝ}
    {Ψ : ℝ → ℂ} {h : ContourFun} (B : AppendixBand α β Ξ Ψ h)
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    TquadFormKernel (fun s z => etaScaleKernel N 0 ρ s (starRingEnd ℂ z) /
      ((1+s)*(1+starRingEnd ℂ z))) α β h =
      -(singularSeries N : ℂ) * ∑' j, (etaScaleWeight ρ j : ℂ) *
        etaScaleInner N 0 Ξ α β (appendixProfileOfDensity Ψ) j := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let f := appendixProfileOfDensity Ψ
  let S := fun ε => ∑' j, (etaScaleWeight ρ j : ℂ) * etaScaleInner N ε Ξ α β f j
  have hS : Tendsto S (𝓝[>] 0) (𝓝 (S 0)) := by
    obtain ⟨b, hb, hdom⟩ := etaScale_summable_majorant (α := α) (β := β) hN B.nonnegXi (appendixProfile_of_appendixBand B)
    apply tendsto_tsum_of_dominated_convergence hb
    · intro j
      exact (continuous_const.mul (etaScaleInner_continuous hN B.nonnegXi j)).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hdom (le_of_lt hε) hρ hρ'
  let U := fun ε s z => etaScaleKernel N ε ρ s (starRingEnd ℂ z) / ((1+s)*(1+starRingEnd ℂ z))
  have he (ε : ℝ) : TquadFormKernel (etaScaleContourKernel N ε ρ) α β h = -TquadFormKernel (U ε) α β h := by
    change TquadFormKernel (fun s z => etaScaleContourKernel N ε ρ s z) α β h = _
    simp only [etaScaleContourKernel, neg_div, TquadFormKernel_neg, U]
  have hc := (etaScaleContour_quadForm_abel_limit (N := N) B hα hβ hα' hβ' hρ hρ').neg
  simp only [he, neg_neg] at hc
  have hsame : (fun ε => TquadFormKernel (U ε) α β h) =ᶠ[𝓝[>] 0] fun ε => -(singularSeries N : ℂ) * S ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact etaScaleKernel_quadForm_eq_iterated B hα hβ hα' hβ' hab hN hε hρ hρ'
  exact tendsto_nhds_unique (hc.congr' hsame) (hS.const_mul _)

end BandCollapse
