import ConditionalGoldbach.Proofs.PrimePairs
import Main

/-! # Li–Liu's main theorem in the original arithmetic and spectral definitions -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

/-- The separately formalized Dirichlet theorem supplies the modulus premise of Li–Liu. -/
theorem liLiu_eventual_GRH : EvenEventually GRH :=
  ⟨0, fun _ _ _ _ _ _ χ prim => LFunction_eq_zero_re_of_isPrimitive _ χ prim⟩

/-- Original Theorem 1.1 for every admissible weight. Its only additional
analytic input is the spectral zero-free condition at the proposed width. -/
theorem liLiu_main_asymptotic (φ : ℝ → ℝ) (hφ : IsWeight φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ → ℝ, HypothesisS h →
      EvenEventually (fun N => |goldbach N φ - weightMass φ * singularSeries N| ≤
        C * singularSeries N / h N) ∧
      EvenAsymptotic (fun N => goldbach N φ) (fun N => weightMass φ * singularSeries N) := by
  obtain ⟨C, hC, estimate⟩ := theorem_1_1 φ hφ
  exact ⟨C, hC, fun h hS => estimate h liLiu_eventual_GRH hS⟩

/-- Quantitative prime-pair consequence for p in [N/3,2N/3]. The fixed
smooth weight witnessing this conclusion exists in the original library. -/
theorem liLiu_prime_pairs_of_some_S (hS : ∃ h, HypothesisS h) :
    ∃ C : ℝ, 0 < C ∧ EvenEventually (fun N =>
      C * singularSeries N * N / Real.log N ^ 2 ≤ (PrimePairCount N : ℝ)) := by
  obtain ⟨φ, hφ⟩ := theorem_1_1_weight_exists
  exact primePair_consequence φ hφ liLiu_eventual_GRH (Or.inr hS)

/-- In particular the original spectral condition implies the ordinary
two-prime conclusion for every sufficiently large even integer. -/
theorem liLiu_eventual_goldbach_of_some_S (hS : ∃ h, HypothesisS h) :
    EvenEventually (fun N => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  obtain ⟨C, hC, bound⟩ := liLiu_prime_pairs_of_some_S hS
  obtain ⟨L, valid⟩ := bound.and evenEventually_large
  refine ⟨L, fun N hN even => ?_⟩
  obtain ⟨hb, large⟩ := valid N hN even
  obtain ⟨four, hlog, _⟩ := large_parameters large
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcount : 0 < (PrimePairCount N : ℝ) :=
    (div_pos (mul_pos (mul_pos hC (singularSeries_pos N)) hn) (sq_pos_of_pos hlog)).trans_le hb
  have hnat : 0 < PrimePairCount N := by exact_mod_cast hcount
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hnat
  obtain ⟨range, hprime, hq, _⟩ := Finset.mem_filter.mp hp
  have hpN := Finset.mem_range.mp range
  exact ⟨p, N - p, hprime, hq, by omega⟩

end BandCollapse
