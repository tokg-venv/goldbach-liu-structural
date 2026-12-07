import Lemma34Hyp
import ConditionalGoldbach.Proofs.GammaDifference
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The logarithmic Gamma bound used in Lemma 3.4 -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Filter
open scoped Topology
namespace BandCollapse

private theorem inv_norm_le (z : ℂ) (hz : 1/2 ≤ z.re) (n : ℕ) :
    ‖1 / (z+(n:ℂ))‖ ≤ 2/((n:ℝ)+1) := by
  have h := Complex.re_le_norm (z+(n:ℂ))
  simp only [Complex.add_re, Complex.natCast_re] at h
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [norm_div, norm_one]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  linarith

/-- Split the digamma difference series at a positive natural cutoff. Its
initial terms have a harmonic bound and its remaining terms telescope. -/
theorem gammaLogDeriv_difference_cutoff {u v : ℂ} (hu : 1/2 ≤ u.re) (hv : 1/2 ≤ v.re)
    (k : ℕ) (hk : 0<k) :
    ‖GammaLogDeriv u-GammaLogDeriv v‖ ≤ 4*(1+Real.log k)+4*‖u-v‖/k := by
  let f (n : ℕ) := 1/(v+(n:ℂ))-1/(u+(n:ℂ))
  have head : ∑ n ∈ Finset.range k, ‖f n‖ ≤ 4*(1+Real.log k) := by
    have hj (n : ℕ) : ‖f n‖ ≤ 4*((n:ℝ)+1)⁻¹ := by
      have h := (norm_sub_le (1/(v+(n:ℂ))) (1/(u+(n:ℂ)))).trans
        (add_le_add (inv_norm_le v hv n) (inv_norm_le u hu n))
      simpa only [f, div_eq_mul_inv, ← add_mul, show (2:ℝ)+2=4 by norm_num] using h
    calc
      _ ≤ ∑ n ∈ Finset.range k, 4*((n:ℝ)+1)⁻¹ := Finset.sum_le_sum fun n _ => hj n
      _ = 4*(harmonic k : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log k
  have tail (m : ℕ) : ∑ j ∈ Finset.range m, ‖f (k+j)‖ ≤
      4*‖u-v‖*((k:ℝ)⁻¹ - ((k:ℝ)+m)⁻¹) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hx : 0 < (k:ℝ)+m := by positivity
      have hrat : 1 / ((k:ℝ)+m+1)^2 ≤ ((k:ℝ)+m)⁻¹ - ((k:ℝ)+m+1)⁻¹ := by
        field_simp
        nlinarith
      have hj := gamma_resolvent_norm_bound u v (1/2) (by norm_num) (by norm_num) hu hv (k+m)
      rw [Finset.sum_range_succ]
      refine (add_le_add ih hj).trans ?_
      push_cast
      have h := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ 4*‖u-v‖)
      dsimp only [f] at *
      ring_nf at h ⊢
      linarith
  have hs := Gamma_logDeriv_difference_hasSum (u := u) (v := v) (by linarith) (by linarith)
  apply le_of_tendsto hs.tendsto_sum_nat.norm
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply (norm_sum_le _ _).trans
  change ∑ j ∈ Finset.range (k+m), ‖f j‖ ≤ _
  rw [Finset.sum_range_add]
  apply (add_le_add head (tail m)).trans
  have h : 0 ≤ 4*‖u-v‖*((k:ℝ)+m)⁻¹ := by positivity
  linarith [show 4*‖u-v‖/(k:ℝ) = 4*‖u-v‖*(k:ℝ)⁻¹ by ring]

/-- Stirling's difference estimate on exactly the compact strips in
`Lemma33Data.gamma_stirling`, obtained from the convergent digamma series. -/
theorem gammaLogDeriv_strip {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖GammaLogDeriv (3/4 + ((σ:ℂ)+(t:ℂ)*Complex.I)/2) - GammaLogDeriv (3/2)‖ ≤
        C * Real.log (|t|+2) := by
  let A := 4 + 4*(b+4)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4+A/Real.log 2,by positivity,fun σ hσ t => ?_⟩
  let k := ⌊|t|+2⌋₊
  have h₀ : 0 ≤ |t|+2 := by positivity
  have hkle : (k:ℝ) ≤ |t|+2 := Nat.floor_le h₀
  have hkt : |t|+2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith [abs_nonneg t])
  let u : ℂ := 3/4 + ((σ:ℂ)+(t:ℂ)*Complex.I)/2
  have hu : 1/2 ≤ u.re := by simp [u]; linarith [hσ.1]
  have hd : ‖u-(3/2:ℂ)‖ ≤ (b+4)*k := by
    have he : u-(3/2:ℂ) = ((σ:ℂ)+(t:ℂ)*Complex.I)/2-3/4 := by dsimp [u]; ring
    rw [he]
    have hh := (norm_sub_le (((σ:ℂ)+(t:ℂ)*Complex.I)/2) (3/4:ℂ))
    have hs := norm_add_le (σ:ℂ) ((t:ℂ)*Complex.I)
    norm_num [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le hσ.1)] at hh hs
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hσ.2, mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hk1)]
  have cut := gammaLogDeriv_difference_cutoff hu (by norm_num : 1/2 ≤ (3/2:ℂ).re) k hk
  have htail : 4*‖u-(3/2:ℂ)‖/(k:ℝ) ≤ 4*(b+4) := by
    apply (div_le_iff₀ (by exact_mod_cast hk)).mpr
    linarith
  have hl := Real.log_le_log (by exact_mod_cast hk) hkle
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith [abs_nonneg t] : 2≤|t|+2)
  have hscale := mul_le_mul_of_nonneg_left h2 (div_nonneg hA hlog.le)
  rw [div_mul_cancel₀ _ hlog.ne'] at hscale
  change ‖GammaLogDeriv u - _‖ ≤ _
  dsimp [A] at *
  linarith

end BandCollapse
