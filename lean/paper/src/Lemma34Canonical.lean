import Lemma34Identity
import Lemma34UniformGrowth
import Lemma34GammaStrip
import ConditionalGoldbach.Proofs.CharacterZeroExpansion

/-! # Lemma 3.4 with zeros counted by their analytic multiplicity -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

private theorem modulusGRH (N : ℕ) : ConditionalGoldbach.GRH N :=
  fun d _ _ χ => grh_primitive_dirichletL_zeros d χ

theorem echi_eq_eulerCorrection {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℂ) :
    echi χ u = eulerCorrection χ u := by
  classical
  simp only [echi, eulerCorrection, Finset.sum_filter]

/-- The Euler correction for the inducing primitive character, throughout the open half-plane. -/
theorem logDeriv_eq_primitive_add_echi {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) {u : ℂ} (hu : 1/2 < u.re) :
    logDeriv χ.LFunction u = logDeriv χ.primitiveCharacter.LFunction u + echi χ u := by
  have hn := odd_character_ne_one χ hχ
  rw [echi_eq_eulerCorrection]
  exact logDeriv_eq_primitive_add_euler χ hn (by linarith)
    (grh_dirichletL_nonvanishing _ _ _ hu (Or.inl (primitiveCharacter_ne_one_of_ne_one χ hn)))

/-- The project zero series, indexed by every zero together with each occurrence up to
its analytic order. -/
def canonicalZchi {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ZeroIndex χ.primitiveCharacter,
    ((s - (k.val.1.im : ℂ) * Complex.I)⁻¹ - ((3/2 : ℂ) - (k.val.1.im : ℂ) * Complex.I)⁻¹)

private theorem zeroTerm_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (k : ZeroIndex χ.primitiveCharacter) :
    (s - (k.val.1.im : ℂ)*Complex.I)⁻¹ - ((3/2:ℂ) - (k.val.1.im : ℂ)*Complex.I)⁻¹ =
      1/(1/2+s-k.val.1) - 1/(2-k.val.1) := by
  have hx := grh_dirichletL_zeros _ χ.primitiveCharacter k.val.1 k.property.1 k.property.2.1 k.property.2.2.1
  have hz : k.val.1 = 1/2 + (k.val.1.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hx]
  have h₁ : 1/2+s-k.val.1 = s - (k.val.1.im : ℂ)*Complex.I := by
    nth_rw 1 [hz]
    ring
  have h₂ : 2-k.val.1 = 3/2 - (k.val.1.im : ℂ)*Complex.I := by
    nth_rw 1 [hz]
    ring
  rw [h₁, h₂]
  simp only [one_div]

theorem canonicalZchi_eq_zeroDifference {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    canonicalZchi χ s = zeroDifference χ.primitiveCharacter (1/2+s) 2 :=
  tsum_congr (zeroTerm_eq χ s)

private theorem completedL_primitive_ne {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) {z : ℂ} (hz : 1/2 < z.re) : completedL χ.primitiveCharacter z ≠ 0 := by
  have hp := primitiveCharacter_ne_one_of_ne_one χ (odd_character_ne_one χ hχ)
  exact fun h => grh_dirichletL_nonvanishing _ _ _ hz (Or.inl hp)
    ((completedL_eq_zero_iff _ hp χ.primitiveCharacter_isPrimitive z).mp h).2.2

/-- The canonical series converges absolutely at every point of the open right half-plane. -/
theorem canonicalZchi_summable_norm {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) {s : ℂ} (hs : 0<s.re) :
    Summable (fun k : ZeroIndex χ.primitiveCharacter =>
      ‖(s-(k.val.1.im : ℂ)*Complex.I)⁻¹-((3/2:ℂ)-(k.val.1.im : ℂ)*Complex.I)⁻¹‖) := by
  simp_rw [zeroTerm_eq χ s]
  exact primitive_zero_difference_summable_norm _
    (primitiveCharacter_ne_one_of_ne_one χ (odd_character_ne_one χ hχ)) χ.primitiveCharacter_isPrimitive _ _
    (completedL_primitive_ne hχ (by norm_num; exact hs)) (completedL_primitive_ne hχ (by norm_num))

/-- (3.5) counts occurrences of the inducing primitive character's zeros uniformly
in all unit strips, with one constant for all odd characters. -/
theorem canonical_zero_strip_count : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ.Odd → ∀ t : ℝ, (zeroWindow χ.primitiveCharacter t).Finite ∧
      ((zeroWindow χ.primitiveCharacter t).ncard : ℝ) ≤ C*Real.log ((χ.conductor:ℝ)*(|t|+2)) := by
  obtain ⟨C,hC,h⟩ := ConditionalGoldbach.lemma_3_3
  exact ⟨C,hC,fun _ _ χ hχ => (h _ inferInstance χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    (primitiveCharacter_odd χ hχ)).2.2⟩

/-- Integer enumerations recover exactly the same series when each zero occurrence
has its own index. -/
theorem Zchi_eq_canonical_of_equiv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (e : ℤ ≃ ZeroIndex χ.primitiveCharacter) (s : ℂ) :
    Zchi (fun n => (e n).val.1.im) s = canonicalZchi χ s :=
  e.tsum_eq (fun k => (s - (k.val.1.im : ℂ) * Complex.I)⁻¹ -
    ((3/2 : ℂ) - (k.val.1.im : ℂ) * Complex.I)⁻¹)

/-- (3.8) with the project's Euler and Gamma normalizations. -/
theorem gchi_eq_lemma34_canonical {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) {s : ℂ} (hs : 0 < s.re) :
    gchi N χ s = canonicalZchi χ s + logDeriv χ.LFunction 2 -
      (1/2) * (GammaLogDeriv (3/4+s/2) - GammaLogDeriv (3/2)) + echi χ (1/2+s) - echi χ 2 := by
  classical
  have h := logDerivative_zero_expansion (modulusGRH N) χ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hχ⟩) s hs
  rw [canonicalZchi_eq_zeroDifference, echi_eq_eulerCorrection, echi_eq_eulerCorrection]
  simpa only [gchi, logDerivative, GammaLogDeriv, logDeriv_apply, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h

/-- General two-point Hadamard identity in the paper's normalization. -/
theorem completedPrimitiveL_logDeriv_difference {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) {u v : ℂ} (hu : 1/2<u.re) (hv : 1/2<v.re) :
    logDeriv (completedPrimitiveL χ) u - logDeriv (completedPrimitiveL χ) v =
      zeroDifference χ.primitiveCharacter u v := by
  have hodd := primitiveCharacter_odd χ hχ
  have hp := primitiveCharacter_ne_one_of_ne_one χ (odd_character_ne_one χ hχ)
  have hL (z : ℂ) (hz : 1/2 < z.re) : χ.primitiveCharacter.LFunction z ≠ 0 :=
    grh_dirichletL_nonvanishing _ _ _ hz (Or.inl hp)
  have H := completedL_logDerivative_difference _ hp χ.primitiveCharacter_isPrimitive u v
    (completedL_primitive_ne hχ hu) (completedL_primitive_ne hχ hv)
  change logDeriv (completedL χ.primitiveCharacter) u - logDeriv (completedL χ.primitiveCharacter) v = _ at H
  rw [completedL_logDeriv_odd _ hodd (by linarith) (hL u hu),
      completedL_logDeriv_odd _ hodd (by linarith) (hL v hv)] at H
  rw [logDeriv_completedPrimitiveL_sub hχ hu hv, ← H]
  unfold GammaLogDeriv
  simp only [logDeriv_apply]
  ring

/-- (3.6) for the completed primitive L-function as normalized in the paper. -/
theorem canonicalZchi_eq_logDeriv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (completedPrimitiveL χ) (1/2+s) - logDeriv (completedPrimitiveL χ) 2 =
      canonicalZchi χ s := by
  rw [canonicalZchi_eq_zeroDifference]
  exact completedPrimitiveL_logDeriv_difference hχ (by norm_num; exact hs) (by norm_num)

/-- (3.9) with one constant for the strip, independent of modulus and character. -/
theorem gchi_growth_on_strip {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, ‖gchi N χ ((σ:ℂ)+(t:ℂ)*Complex.I)‖ ≤
        C * Real.log ((N:ℝ)*(|t|+2)) * (1+Real.log (|t|+2)) := by
  obtain ⟨C,hC,h⟩ := gchi_uniform_log ha hab
  refine ⟨C,hC,fun N _ χ hn σ hσ t => (h N χ hn σ hσ t).trans ?_⟩
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  exact le_mul_of_one_le_right (mul_nonneg hC.le (Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (NeZero.one_le : 1≤N)) hT)))
    (le_add_of_nonneg_right (Real.log_nonneg hT))

/-- For an integer enumeration genuinely respecting analytic multiplicity, both
fields of the legacy Lemma 3.3 input follow from the audited dependencies. -/
theorem lemma33Data_of_zeroIndex_equiv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) (Z : ZeroEnumeration χ) (e : ℤ ≃ ZeroIndex χ.primitiveCharacter)
    (hγ : ∀ n, (e n).val.1.im = Z.γ n) : Lemma33Data χ Z where
  gamma_stirling a b ha hab := gammaLogDeriv_strip ha hab
  mittag_leffler u v hu hv _ _ := by
    rw [completedPrimitiveL_logDeriv_difference hχ hu hv]
    unfold zeroDifference
    rw [← e.tsum_eq]
    apply tsum_congr
    intro n
    let k := e n
    have hreal := grh_dirichletL_zeros _ χ.primitiveCharacter k.val.1 k.property.1 k.property.2.1 k.property.2.2.1
    have hz : (e n).val.1 = 1/2 + (Z.γ n : ℂ)*Complex.I := by
      apply Complex.ext
      · simpa using hreal
      · simpa using hγ n
    rw [hz]
    simp only [one_div]

end BandCollapse
