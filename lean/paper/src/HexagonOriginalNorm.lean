import HexagonMatrix
import LiLiuSpectral
import PrimeLower

/-! # Transfer of the actual arithmetic Hexagon bias to the original Li–Liu operator -/
set_option autoImplicit false
noncomputable section
open Set Finset ConditionalGoldbach GoldbachSpectral GoldbachSpectral435
namespace BandCollapse

/-- The signed quantity used by both formalizations has the same endpoints.
The unused summand at zero has vanishing von Mangoldt weight. -/
theorem hexagonBias_eq_original_oppositeSum (N : ℕ) (B : ℝ→ℝ) :
    hexagonBias N B=oppositeSum N B := by
  classical
  unfold hexagonBias oppositeSum
  rw [← sum_filter]
  apply sum_congr_of_eq_on_inter
  · intro m hm no
    obtain ⟨hi,cp⟩ := mem_filter.mp hm
    have a := mem_Icc.mp hi
    exact (no (mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),cp⟩)).elim
  · intro m hm no
    obtain ⟨hi,cp⟩ := mem_filter.mp hm
    have lt := Finset.mem_range.mp hi
    have z : m=0 := by
      by_contra h
      exact no (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,cp⟩)
    simp [z]
  · intros; rfl

/-- On every sufficiently large even modulus the genuine test controls the
norm of the original residual operator on the original space. The estimate
is uniform in the position and length of the test, with GRH supplied. -/
theorem hexagon_original_operator_transfer :
    ∃ C : ℝ, 0<C ∧ ∃ K : ℕ, ∀ N≥K, Even N → ∀ [NeZero N], ∀ ha : alpha N<beta,
      ∀ H M l r : ℝ, 1≤H → H≤M → M<(N:ℝ)/20 → M≤l → l≤r → r≤2*M → r-l≤H →
      ∀ B : ℝ→ℝ, ContDiff ℝ (⊤ : ℕ∞) B → (∀ x, x∉Set.Icc l r → B x=0) →
        (∀ x, |B x|≤1 ∧ |deriv B x|≤1/H) →
      H*(hexagonBias N B)^2 ≤ C*M^2*N*‖@residualOperator (alpha N) ha N _‖^2 := by
  obtain ⟨C,cp,K,transfer⟩ := shiftTransfer_original
  refine ⟨C,cp,K,?_⟩
  intro N nk even inst ha H M l r one hm sm ml lr rm len B diff supp norm
  have support (x : ℝ) (hx : x∈Function.support B) : x∈Set.Icc l r :=
    Classical.byContradiction (fun h => hx (supp x h))
  have hp : 0<H := by linarith
  have test : ShiftTest N H M B :=
    ⟨one,hm,sm,diff,fun x hx => ⟨ml.trans (support x hx).1,(support x hx).2.trans rm⟩,
      ⟨l,fun x hx => ⟨(support x hx).1,(support x hx).2.trans (by linarith)⟩⟩,
      fun x => ⟨(norm x).1,by have h := (le_div_iff₀ hp).mp (norm x).2; linarith⟩⟩
  have grh := Unconditional.local_GRH N
  have h := transfer N nk even grh H M B test
  rw [eligibleNorm_spec N ha grh,← hexagonBias_eq_original_oppositeSum] at h
  exact h

end BandCollapse
