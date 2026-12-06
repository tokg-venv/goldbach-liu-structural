import LiLiuMain
import UnconditionalAudit

/-! # Asymptotic refutation of R and single-scale characterization of S -/
set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

/-- A cofinal obstruction to Li–Liu's original asymptotic R hypothesis. -/
theorem liLiu_not_eventual_R : ¬ HypothesisR :=
  GoldbachSpectral435.Unconditional.not_R


/-- The cofinal obstruction holds on the operator in the original paper. -/
theorem liLiu_cofinal_norm_growth (d K : ℕ) :
    ∃ N ≥ K, Even N ∧ ∃ inst : NeZero N, ∃ ha : alpha N < beta,
      Real.log N ^ d < (N:ℝ)*‖@residualOperator (alpha N) ha N inst‖^2 :=
  GoldbachSpectral435.norm_lower_on_original GoldbachSpectral435.Unconditional.local_GRH d K

/-- Each prescribed logarithmic width is admissible and fails the zero-free condition. -/
theorem liLiu_prescribed_width_fails (j : ℕ) :
    IsAdmissible (GoldbachSpectral.prescribedH j) ∧ ¬HypothesisS (GoldbachSpectral.prescribedH j) :=
  GoldbachSpectral435.Unconditional.prescribed j

/-- Unconditional equivalence identifying the precise remaining input in
terms of a single scale of arithmetic test functions at large even moduli. -/
theorem liLiu_some_S_iff_discrepancy :
    (∃ h, HypothesisS h) ↔ ∀ ε : ℝ, 0 < ε → EvenEventually (fun N =>
      GoldbachSpectral435.PhysicalTests.ScaleBound N (GoldbachSpectral435.PhysicalTests.scale N)
        (ε * singularSeries N)) :=
  GoldbachSpectral435.Unconditional.some_S_iff_single_scale

end BandCollapse
