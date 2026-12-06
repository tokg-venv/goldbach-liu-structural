import LiLiuSpectral

/-! # Positive and negative arithmetic criteria for Li–Liu's width -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach GoldbachSpectral435.PhysicalTests GoldbachSpectral435.FiniteDiscrepancy
namespace BandCollapse

/-- Failure of every width is equivalent to a single fixed positive error
and an explicit real test exceeding it at arbitrarily large even moduli.
The test may vary with the modulus. -/
theorem liLiu_no_width_iff_cofinal_discrepancy :
    (¬ ∃ h, HypothesisS h) ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ,
      ∃ N ≥ L, Even N ∧ ∃ f : ℝ → ℝ, ∃ _ : FiniteModelWeight f,
        (ε * singularSeries N) * normFunctional (scale N * N) f (alpha N) <
          ‖arithmetic N (scale N * N) f - continuousModel N (scale N) f‖ := by
  classical
  rw [liLiu_some_S_iff_discrepancy]
  simp only [EvenEventually, ScaleBound]
  push Not
  rfl

/-- A uniform estimate for the real tests supplies a common width for
all original admissible weights. Its threshold may depend on the weight. -/
theorem liLiu_main_of_discrepancy
    (bound : ∀ ε : ℝ, 0 < ε → EvenEventually (fun N =>
      ScaleBound N (scale N) (ε * singularSeries N))) :
    ∃ h : ℕ → ℝ, HypothesisS h ∧ ∀ φ : ℝ → ℝ, IsWeight φ →
      ∃ C : ℝ, 0 < C ∧
        EvenEventually (fun N => |goldbach N φ - weightMass φ * singularSeries N| ≤
          C * singularSeries N / h N) ∧
        EvenAsymptotic (fun N => goldbach N φ) (fun N => weightMass φ * singularSeries N) := by
  obtain ⟨h, hs⟩ := liLiu_some_S_iff_discrepancy.mpr bound
  refine ⟨h, hs, ?_⟩
  intro φ hφ
  obtain ⟨C, hp, estimate⟩ := liLiu_main_asymptotic φ hφ
  exact ⟨C, hp, estimate h hs⟩

end BandCollapse
