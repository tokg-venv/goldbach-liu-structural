import DNHol
import MellinDecaySix
import MellinInversion1
import H0Seven12Full

/-!
# Step (7.5) of Li–Liu Lemma 7.2: the diagonal density integral

The density series is (paper Section 4.3, formula (2.11))

  D_N(w) = Σ_{(n,N)=1} Λ(n)² n^{-1-w}        (Re w > 0),

and the diagonal is

  D(N) = N^{-1} Σ_{(n,N)=1} Λ(n)² φ(n/N)²,   φ(u) = u^{-1/2} Φ(u).

This module sets up the real majorant of `D_N` on a vertical line, its convergence, the
resulting uniform bound for `DN N w`, and the double contour integral of (7.5) (definition).
The evaluation (termwise integration and two Mellin inversions) is carried out in the
next round on top of the definitions here.
-/

namespace BandCollapse

open MeasureTheory Filter ArithmeticFunction
open scoped Topology BigOperators

/-- The real majorant of the density series on the vertical line `Re w = σ`:
`Σ_{(n,N)=1} Λ(n)² n^{-1-σ}`. -/
noncomputable def DNmajorant (N : ℕ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + σ))

/-- `Λ(n)² ≤ C_ε n^ε` in the form needed for the majorant comparison. -/
theorem vonMangoldt_sq_le_rpow {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    ((vonMangoldt n : ℝ)) ^ 2 ≤ (4 / eps ^ 2) * (n : ℝ) ^ eps := by
  have h := norm_vonMangoldt_sq_le heps n
  have hcast : ((vonMangoldt n : ℂ) ^ 2) =
      ((((vonMangoldt n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  exact h

/-- `n^{σ/2} n^{-1-σ} = n^{-1-σ/2}` (all `n`). -/
theorem nat_rpow_shift_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ)) = (n : ℝ) ^ (-(1 + σ / 2)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
    rw [Real.zero_rpow (by linarith : σ / 2 ≠ 0),
      Real.zero_rpow (by linarith : (-(1 + σ)) ≠ 0),
      Real.zero_rpow (by linarith : (-(1 + σ / 2)) ≠ 0), mul_zero]
  · rw [← Real.rpow_add (by exact_mod_cast hn)]
    congr 1
    ring

/-- **Convergence of the majorant for `σ > 0`.** -/
theorem summable_DNmajorant {N : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ =>
      (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + σ))) := by
  have heps : 0 < σ / 2 := by linarith
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + σ / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hcmp : Summable (fun n : ℕ => (4 / (σ / 2) ^ 2) * (n : ℝ) ^ (-(1 + σ / 2))) :=
    hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hcmp
  · by_cases h : Nat.Coprime n N
    · rw [ite_eq_left h]
      positivity
    · rw [ite_eq_right h]
      positivity
  · by_cases h : Nat.Coprime n N
    · rw [ite_eq_left h]
      have hΛ := vonMangoldt_sq_le_rpow heps n
      calc ((vonMangoldt n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + σ))
          ≤ ((4 / (σ / 2) ^ 2) * (n : ℝ) ^ (σ / 2)) * (n : ℝ) ^ (-(1 + σ)) :=
            mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (4 / (σ / 2) ^ 2) * ((n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ))) := by ring
        _ = (4 / (σ / 2) ^ 2) * (n : ℝ) ^ (-(1 + σ / 2)) := by rw [nat_rpow_shift_eq n hσ]
    · rw [ite_eq_right h]
      simp only [zero_mul]
      have : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 + σ / 2)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith [show (0:ℝ) ≤ 4 / (σ/2)^2 by positivity]

/-- Pointwise norm of a term of the density series. -/
theorem norm_DN_term {N : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.re = 2 * σ) (n : ℕ) :
    ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w))‖
      = (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) *
        (n : ℝ) ^ (-(1 + 2 * σ)) := by
  by_cases h : Nat.Coprime n N
  · rw [ite_eq_left h, ite_eq_left h]
    have hΛnn : (0 : ℝ) ≤ (vonMangoldt n : ℝ) := vonMangoldt_nonneg
    have hΛcast : ‖((vonMangoldt n : ℂ)) ^ 2‖ = ((vonMangoldt n : ℝ)) ^ 2 := by
      have hcast : ((vonMangoldt n : ℂ) ^ 2) =
          ((((vonMangoldt n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [norm_mul, hΛcast]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hz : ((0 : ℂ)) ^ (-(1 + w)) = 0 := by
        rw [Complex.zero_cpow]
        intro hcon
        have hre := congrArg Complex.re hcon
        simp at hre
        linarith
      rw [show ((0 : ℕ) : ℂ) = (0 : ℂ) by norm_num, hz, norm_zero, mul_zero]
      have hz' : ((0 : ℝ)) ^ (-(1 + 2 * σ)) = 0 :=
        Real.zero_rpow (by linarith : (-(1 + 2 * σ)) ≠ 0)
      rw [show ((0 : ℕ) : ℝ) = (0 : ℝ) by norm_num, hz', mul_zero]
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnorm : ‖(n : ℂ) ^ (-(1 + w))‖ = (n : ℝ) ^ (-(1 + 2 * σ)) := by
        have := Complex.norm_cpow_eq_rpow_re_of_pos hpos (-(1 + w))
        simpa [Complex.ofReal_natCast, hw, mul_comm, mul_left_comm, mul_assoc] using this
      rw [hnorm]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, norm_zero, zero_mul]

/-- **Uniform bound for the density series on a vertical line.** -/
theorem norm_DN_le {N : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.re = 2 * σ) :
    ‖DN N w‖ ≤ DNmajorant N (2 * σ) := by
  rw [DN_eq_tsum_nat]
  have h2σ : 0 < 2 * σ := by linarith
  have hsum : Summable (fun n : ℕ =>
      (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + 2 * σ))) :=
    summable_DNmajorant h2σ
  have hsum' : Summable (fun n : ℕ =>
      ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w))‖) := by
    refine hsum.congr (fun n => (norm_DN_term hσ hw n).symm)
  calc ‖(∑' n : ℕ, (if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w)))‖
      ≤ ∑' n : ℕ, ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w))‖ :=
        norm_tsum_le_tsum_norm hsum'
    _ = ∑' n : ℕ, (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + 2 * σ)) :=
        tsum_congr (fun n => norm_DN_term hσ hw n)
    _ = DNmajorant N (2 * σ) := rfl

/-- **The double contour integral of (7.5).** -/
noncomputable def doubleContourDN (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) ^ 2 *
    ∫ t : ℝ, ∫ u : ℝ,
      mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      mellin Φ ((σ : ℂ) + (u : ℂ) * Complex.I) *
      ((N : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I))) *
      DN N (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I))

end BandCollapse