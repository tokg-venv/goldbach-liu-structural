import VMLog
import DNNat
import DirichletDiff2
import Mathlib

/-!
# Proposition 4.5: D_N is holomorphic

`D_N(w)` is the Dirichlet series of `Lambda(n)^2` over the `n` coprime to `N`,
evaluated at `1 + w`.  Since `Lambda(n)^2 = O(n^eps)`, the differentiability of
Dirichlet series (`DirichletDiff2`) gives its holomorphy on `Re w > 2 eps`. -/

open MeasureTheory ArithmeticFunction

namespace BandCollapse

/-- **`D_N` is holomorphic on a half-plane.** -/
theorem DN_differentiableAt {N : ℕ} {eps : ℝ} (heps : 0 < eps) {w : ℂ}
    (hw : 1 + 2 * eps < (1 + w).re) :
    DifferentiableAt ℂ (fun w : ℂ => DN N w) w := by
  classical
  have hC : (0:ℝ) ≤ 4 / eps ^ 2 := by positivity
  have h0 : (if Nat.Coprime 0 N then ((vonMangoldt 0 : ℂ) ^ 2) else 0) = 0 := by
    by_cases h : Nat.Coprime 0 N
    · rw [ite_eq_left h]
      simp
    · rw [ite_eq_right h]
  have hgrow : ∀ n : ℕ,
      ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ) ^ 2) else 0)‖
        ≤ (4 / eps ^ 2) * (n : ℝ) ^ eps := by
    intro n
    by_cases h : Nat.Coprime n N
    · rw [ite_eq_left h]
      exact norm_vonMangoldt_sq_le heps n
    · rw [ite_eq_right h, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) eps)
  have hfun : (fun w : ℂ => DN N w) = fun w => ∑' n : ℕ,
      (if Nat.Coprime n N then ((vonMangoldt n : ℂ) ^ 2) else 0) *
        (n : ℂ) ^ ((-1 : ℂ) * (1 + w)) := by
    funext w
    rw [DN_eq_tsum_nat]
    congr 1 with n
    rw [show -(1 + w) = (-1 : ℂ) * (1 + w) by ring]
  rw [hfun]
  have hmain : DifferentiableAt ℂ (fun s : ℂ => ∑' n : ℕ,
      (if Nat.Coprime n N then ((vonMangoldt n : ℂ) ^ 2) else 0) *
        (n : ℂ) ^ ((-1 : ℂ) * s)) (1 + w) :=
    (hasDerivAt_dirichlet hC heps h0 hgrow hw).differentiableAt
  exact hmain.comp w ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)

end BandCollapse