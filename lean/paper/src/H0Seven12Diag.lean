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
open scoped Topology BigOperators ENNReal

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


/-- **(7.5) inversion data**: for a `C^7` window function supported with a margin, all
hypotheses of `MellinInversion1.mellinInversion_of_window` are available.  We package them
as the contour formula for `Φ` itself. -/
theorem Phi_eq_contour_of_ContDiff {Φ : ℝ → ℂ} {r σ : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) {u : ℝ} (hu : 0 < u) :
    Φ u = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
      (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  obtain ⟨M₆, hPS⟩ := PhiSix_of_ContDiff hr hr2 hΦ hsupp
  have hcont : Continuous Φ := hPS.hcont 0 (by norm_num)
  have hMΦ : ∃ M : ℝ, ∀ x : ℝ, ‖Φ x‖ ≤ M := by
    refine exists_bound_of_continuous_of_support_subset (a := 1 / 3 + r) (b := 2 / 3 - r)
      hcont ?_
    intro x hx
    exact hsupp x hx
  obtain ⟨MΦ, hMΦ⟩ := hMΦ
  have hM₂ : ∃ M : ℝ, ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M := by
    have hcont2 : Continuous (fun x : ℝ => (deriv^[2]) Φ x) := hPS.hcont 2 (by norm_num)
    have hcont2' : Continuous (fun x : ℝ => deriv (deriv Φ) x) := by
      simpa [Function.iterate_succ_apply', Function.iterate_one] using hcont2
    refine exists_bound_of_continuous_of_support_subset (a := 1 / 3) (b := 2 / 3) hcont2' ?_
    intro x hx
    have hx' : (deriv^[2]) Φ x ≠ 0 := by
      simpa [Function.iterate_succ_apply', Function.iterate_one] using hx
    exact hPS.hsupp 2 (by norm_num) x hx'
  obtain ⟨M₂, hM₂⟩ := hM₂
  have hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro x hx
    have hx' : (deriv^[2]) Φ x ≠ 0 := by
      simpa [Function.iterate_succ_apply', Function.iterate_one] using hx
    exact hPS.hsupp 2 (by norm_num) x hx'
  have hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro x hx
    have hx' : (deriv^[1]) Φ x ≠ 0 := by
      simpa [Function.iterate_one] using hx
    exact hPS.hsupp 1 (by norm_num) x hx'
  have hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x := hPS.hder 0 (by norm_num)
  have hcd : Continuous (deriv Φ) := by
    have h := hPS.hcont 1 (by norm_num)
    simpa [Function.iterate_one] using h
  have hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x := hPS.hder 1 (by norm_num)
  have hcd' : Continuous (deriv (deriv Φ)) := by
    have h := hPS.hcont 2 (by norm_num)
    simpa [Function.iterate_succ_apply', Function.iterate_one] using h
  have hsupp0 : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    hPS.hsupp 0 (by norm_num)
  have hφ := phi_eq_contour (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) hu hσ hMΦ hcont hM₂
    hsupp₂ hsupp0 hsupp' hdiff hcd hdiff' hcd'
  have hsqrt : ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    exact Complex.ofReal_cpow hu.le (1 / 2)
  have hne : ((Real.sqrt u : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr hu
    exact_mod_cast hpos.ne'
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  calc Φ u = ((Real.sqrt u : ℝ) : ℂ) * ((((Real.sqrt u : ℝ) : ℂ)⁻¹) * Φ u) := by
        field_simp
    _ = ((Real.sqrt u : ℝ) : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by rw [hφ]
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        rw [show ((Real.sqrt u : ℝ) : ℂ) *
            ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
              (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
            = (1 / (2 * (Real.pi : ℂ))) * (((Real.sqrt u : ℝ) : ℂ) *
              ∫ t : ℝ, (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) by ring]
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        show ((Real.sqrt u : ℝ) : ℂ) * ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
          = (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        rw [hsqrt, ← mul_assoc, ← Complex.cpow_add _ _ hu0]
        congr 2
        push_cast
        ring

/-- `(1 + |t|)^{-6}` is integrable on `ℝ`. -/
theorem integrable_one_add_abs_rpow_neg_six :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(6 : ℝ))) := by
  have hcont : Continuous fun t : ℝ => (1 + |t|) ^ (-(6 : ℝ)) := by
    have hbase : Continuous fun t : ℝ => ((1 + |t|) ^ 6)⁻¹ :=
      Continuous.inv₀ (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ 6)
        (fun t => by positivity)
    refine hbase.congr (fun t => ?_)
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
    norm_num
  refine Integrable.mono' integrable_inv_one_add_sq hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : (1 + |t|) ^ (-(6 : ℝ)) = ((1 + |t|) ^ 6)⁻¹ := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
    norm_num
  rw [h1]
  have h2 : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 6 := by
    have hsq : (1 + |t|) ^ 2 = 1 + 2 * |t| + t ^ 2 := by
      rw [show (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 by ring, sq_abs t]
    have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      rw [hsq]
      nlinarith [abs_nonneg t]
    exact le_trans hle (pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + |t| by linarith [abs_nonneg t])
      (by norm_num : (2 : ℕ) ≤ 6))
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) h2

/-- The integrand of (7.5), as a function on the product space. -/
noncomputable def diagIntegrand (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let s : ℂ := (σ : ℂ) + (p.1 : ℂ) * Complex.I
  let z : ℂ := (σ : ℂ) + (p.2 : ℂ) * Complex.I
  mellin Φ s * mellin Φ z * (N : ℂ) ^ (s + z) * DN N (s + z)
/-- **The double contour integral of (7.5)**, as an integral over the product space
`ℝ × ℝ` (the iterated form of the paper is the same integral by Fubini). -/
noncomputable def doubleContourDN (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) ^ 2 * ∫ p : ℝ × ℝ, diagIntegrand N Φ σ p

/-- **The `n`-th term of the expanded (7.5) integrand.** -/
noncomputable def diagTerm (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  let s : ℂ := (σ : ℂ) + (p.1 : ℂ) * Complex.I
  let z : ℂ := (σ : ℂ) + (p.2 : ℂ) * Complex.I
  (if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) *
    (mellin Φ s * mellin Φ z * ((N : ℂ) ^ (s + z) * (n : ℂ) ^ (-(1 + (s + z)))))

/-- `DNmajorant` is nonnegative. -/
theorem DNmajorant_nonneg (N : ℕ) (σ : ℝ) : 0 ≤ DNmajorant N σ := by
  refine tsum_nonneg (fun n => ?_)
  by_cases h : Nat.Coprime n N
  · rw [ite_eq_left h]
    positivity
  · rw [ite_eq_right h]
    positivity

/-- `((1 + |t|)^6)⁻¹` is integrable on `ℝ`. -/
theorem integrable_inv_pow_six : Integrable (fun t : ℝ => ((1 + |t|) ^ 6)⁻¹) := by
  refine Integrable.congr integrable_one_add_abs_rpow_neg_six
    (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
  norm_num

/-- **(7.5) integrand is integrable** on `ℝ²` for `σ > 0`, `N > 0`, and a `C^7` window
function `Φ` supported with a margin. -/
theorem integrable_diagIntegrand {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {r σ : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) : Integrable (diagIntegrand N Φ σ) := by
  obtain ⟨M₆, hPS⟩ := PhiSix_of_ContDiff hr hr2 hΦ hsupp
  obtain ⟨C, hC⟩ := norm_mellin_decay_six (Φ := Φ) (M₆ := M₆) (a := σ) (b := σ)
    hσ hPS.hder (fun n hn => hPS.hcont (n + 1) (by omega))
    (fun n hn x hx => hPS.hsupp n (by omega) x hx) hPS.hM
  have hdecay : ∀ t : ℝ, ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C / (1 + |t|) ^ 6 := fun t => hC σ ⟨le_rfl, le_rfl⟩ t
  have hC0 : 0 ≤ C := by
    have h := hdecay 0
    have h2 : (0 : ℝ) ≤ C / (1 + |(0 : ℝ)|) ^ 6 := le_trans (norm_nonneg _) h
    simpa using h2
  have hsupp0 : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    hPS.hsupp 0 (by norm_num)
  have hcont0 : Continuous Φ := hPS.hcont 0 (by norm_num)
  obtain ⟨MΦ, hMΦ⟩ := exists_bound_of_continuous_of_support_subset (a := 1 / 3) (b := 2 / 3)
    hcont0 hsupp0
  have hline : Continuous fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_mellin_vertical (c := σ) (M := MΦ) hσ hsupp0 hcont0 hMΦ le_rfl
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hN.ne')
  have hcontInt : Continuous (diagIntegrand N Φ σ) := by
    have h1 : Continuous fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) :=
      hline.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) :=
      hline.comp (by fun_prop)
    have hexp : Continuous fun p : ℝ × ℝ =>
        ((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have hcp : Continuous fun p : ℝ × ℝ =>
        (N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      hexp.const_cpow (Or.inl hNne)
    have hDNOn : ContinuousOn (fun w : ℂ => DN N w) {w : ℂ | 0 < w.re} := by
      intro w hw
      have hwre : 0 < w.re := hw
      exact (DN_differentiableAt (N := N) (eps := w.re / 4) (by linarith)
        (by rw [Complex.add_re, Complex.one_re]; linarith)).continuousAt.continuousWithinAt
    have hmap : Continuous fun p : ℝ × ℝ =>
        ((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have hmem : ∀ p : ℝ × ℝ,
        ((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) ∈
          {w : ℂ | 0 < w.re} := by
      intro p
      show 0 < (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)).re
      simp [Complex.add_re]
      linarith
    have hDN : Continuous fun p : ℝ × ℝ =>
        DN N (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      simpa only [Function.comp_def] using hDNOn.comp_continuous hmap hmem
    show Continuous fun p : ℝ × ℝ =>
        mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
        mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
        ((N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I))) *
        DN N (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I))
    exact ((h1.mul h2).mul hcp).mul hDN
  have hM0 : 0 ≤ DNmajorant N (2 * σ) := DNmajorant_nonneg N (2 * σ)
  have hNpow : (0 : ℝ) ≤ (N : ℝ) ^ (2 * σ) := Real.rpow_nonneg (by positivity) _
  have hK0 : 0 ≤ C * C * (N : ℝ) ^ (2 * σ) * DNmajorant N (2 * σ) := by positivity
  have hprod : Integrable (fun p : ℝ × ℝ =>
      ((1 + |p.1|) ^ 6)⁻¹ * ((1 + |p.2|) ^ 6)⁻¹) :=
    Integrable.mul_prod integrable_inv_pow_six integrable_inv_pow_six
  have hg : Integrable (fun p : ℝ × ℝ =>
      C * C * (N : ℝ) ^ (2 * σ) * DNmajorant N (2 * σ) *
        (((1 + |p.1|) ^ 6)⁻¹ * ((1 + |p.2|) ^ 6)⁻¹)) :=
    hprod.const_mul _
  refine Integrable.mono' hg hcontInt.aestronglyMeasurable ?_
  filter_upwards with p
  have hdec1 := hdecay p.1
  have hdec2 := hdecay p.2
  have hnormN : ‖(N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
      ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ = (N : ℝ) ^ (2 * σ) := by
    have hbase : (N : ℂ) = ((N : ℝ) : ℂ) := by norm_num
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (x := (N : ℝ))
      (by exact_mod_cast hN)]
    congr 1
    simp [Complex.add_re]
    ring
  have hDNb : ‖DN N (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
      ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ ≤ DNmajorant N (2 * σ) := by
    refine norm_DN_le hσ ?_
    simp [Complex.add_re]
    ring
  calc ‖diagIntegrand N Φ σ p‖
      = ‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
          ‖(N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ *
          ‖DN N (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ := by
        simp [diagIntegrand, mul_assoc]
    _ ≤ (C / (1 + |p.1|) ^ 6) * (C / (1 + |p.2|) ^ 6) *
          ((N : ℝ) ^ (2 * σ)) * DNmajorant N (2 * σ) := by
        have ha0 : (0 : ℝ) ≤ C / (1 + |p.1|) ^ 6 :=
          div_nonneg hC0 (by positivity)
        have hb0 : (0 : ℝ) ≤ C / (1 + |p.2|) ^ 6 :=
          div_nonneg hC0 (by positivity)
        have hAB : ‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
            ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤
              (C / (1 + |p.1|) ^ 6) * (C / (1 + |p.2|) ^ 6) :=
          mul_le_mul hdec1 hdec2 (norm_nonneg _) ha0
        have hABC : ‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
            ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
            ‖(N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
              ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ ≤
              (C / (1 + |p.1|) ^ 6) * (C / (1 + |p.2|) ^ 6) * ((N : ℝ) ^ (2 * σ)) :=
          mul_le_mul hAB hnormN.le (norm_nonneg _) (mul_nonneg ha0 hb0)
        exact mul_le_mul hABC hDNb (norm_nonneg _) (mul_nonneg (mul_nonneg ha0 hb0) hNpow)
    _ = C * C * (N : ℝ) ^ (2 * σ) * DNmajorant N (2 * σ) *
          (((1 + |p.1|) ^ 6)⁻¹ * ((1 + |p.2|) ^ 6)⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- The zeroth term of the expansion vanishes. -/
theorem diagTerm_zero (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) : diagTerm N Φ σ 0 = 0 := by
  funext p
  unfold diagTerm
  have hΛ : (vonMangoldt 0 : ℂ) = 0 := by
    rw [show (vonMangoldt 0 : ℂ) = ((vonMangoldt 0 : ℝ) : ℂ) by norm_num]
    simp
  simp

/-- **Continuity of each expanded term.** -/
theorem continuous_diagTerm {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {σ MΦ : ℝ} (hσ : 0 < σ)
    (hcont : Continuous Φ) (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hM : ∀ x : ℝ, ‖Φ x‖ ≤ MΦ) (n : ℕ) : Continuous (diagTerm N Φ σ n) := by
  have hline : Continuous fun t : ℝ => mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_mellin_vertical (c := σ) (M := MΦ) hσ hsupp hcont hM le_rfl
  have h1 : Continuous fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) :=
    hline.comp (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ => mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) :=
    hline.comp (by fun_prop)
  have hexp : Continuous fun p : ℝ × ℝ =>
      ((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hN.ne')
  have hcpN : Continuous fun p : ℝ × ℝ =>
      (N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    hexp.const_cpow (Or.inl hNne)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [diagTerm_zero]
    exact continuous_const
  · have hnne : (n : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact_mod_cast this.ne'
    have hexp2 : Continuous fun p : ℝ × ℝ =>
        -(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I))) :=
      by fun_prop
    have hcpn : Continuous fun p : ℝ × ℝ =>
        (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((σ : ℂ) + (p.2 : ℂ) * Complex.I)))) :=
      hexp2.const_cpow (Or.inl hnne)
    have hprod : Continuous fun p : ℝ × ℝ =>
        mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
        mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
        ((N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((σ : ℂ) + (p.2 : ℂ) * Complex.I))))) := by
      fun_prop
    by_cases hcop : Nat.Coprime n N
    · rw [show diagTerm N Φ σ n = fun p : ℝ × ℝ =>
          ((vonMangoldt n : ℂ)) ^ 2 *
            (mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
            mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
            ((N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) *
              (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
                ((σ : ℂ) + (p.2 : ℂ) * Complex.I)))))) by
        funext p
        simp [diagTerm, hcop]]
      exact continuous_const.mul hprod
    · rw [show diagTerm N Φ σ n = 0 by
          funext p
          simp [diagTerm, hcop]]
      exact continuous_const

/-- **Pointwise expansion of the (7.5) integrand into its `n`-th terms.** -/
theorem diagIntegrand_eq_tsum {N : ℕ} {Φ : ℝ → ℂ} {σ : ℝ} (p : ℝ × ℝ) :
    diagIntegrand N Φ σ p = ∑' n : ℕ, diagTerm N Φ σ n p := by
  unfold diagIntegrand
  dsimp only
  rw [DN_eq_tsum_nat]
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  unfold diagTerm
  ring

/-- Real coefficient of the `n`-th term: `(Λ(n))²` when `(n,N)=1`, else `0`. -/
noncomputable def diagCoeff (N n : ℕ) : ℝ :=
  if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0

theorem diagCoeff_nonneg (N n : ℕ) : 0 ≤ diagCoeff N n := by
  unfold diagCoeff
  split_ifs with h
  · positivity
  · exact le_rfl

theorem diagTerm_eq_coeff (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    diagTerm N Φ σ n p = (diagCoeff N n : ℂ) *
      (mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
       mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
       ((N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((σ : ℂ) + (p.2 : ℂ) * Complex.I)))))) := by
  unfold diagTerm diagCoeff
  split_ifs with h
  · push_cast
    ring
  · simp

/-- Pointwise bound for the `n`-th term of the (7.5) expansion. -/
theorem norm_diagTerm_le {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {σ C : ℝ} {hC : 0 ≤ C}
    (hdec : ∀ t : ℝ, ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6)
    (n : ℕ) (p : ℝ × ℝ) :
    ‖diagTerm N Φ σ n p‖ ≤ diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
      (C * C * (N : ℝ) ^ (2 * σ)) *
      (((1 + |p.1|) ^ 6)⁻¹ * ((1 + |p.2|) ^ 6)⁻¹) := by
  rw [diagTerm_eq_coeff]
  have hw : (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
      ((σ : ℂ) + (p.2 : ℂ) * Complex.I)).re = 2 * σ := by
    simp [Complex.add_re]
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : diagCoeff N 0 = 0 := by
      unfold diagCoeff
      have h0 : (vonMangoldt 0 : ℝ) = 0 := by simp
      simp [h0]
    rw [hz]
    simp
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hcoeff0 : 0 ≤ diagCoeff N n := diagCoeff_nonneg N n
    have hnpow : ‖(n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
        ((σ : ℂ) + (p.2 : ℂ) * Complex.I))))‖ = (n : ℝ) ^ (-(1 + 2 * σ)) := by
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hbase : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_num
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (x := (n : ℝ)) hpos]
      simp [Complex.add_re]
      congr 1
      ring
    have hNpow : ‖(N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
        ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ = (N : ℝ) ^ (2 * σ) := by
      have hbase : (N : ℂ) = ((N : ℝ) : ℂ) := by norm_num
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (x := (N : ℝ)) hNpos]
      simp [Complex.add_re]
      congr 1
      ring
    have hdec1 := hdec p.1
    have hdec2 := hdec p.2
    have hi1 : (0 : ℝ) ≤ ((1 + |p.1|) ^ 6)⁻¹ := by positivity
    have hi2 : (0 : ℝ) ≤ ((1 + |p.2|) ^ 6)⁻¹ := by positivity
    have hNpow0 : (0 : ℝ) ≤ (N : ℝ) ^ (2 * σ) := Real.rpow_nonneg (by positivity) _
    have hnpow0 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 + 2 * σ)) := Real.rpow_nonneg (by positivity) _
    calc ‖(diagCoeff N n : ℂ) * (mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
          mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
          ((N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
             ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) *
           (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
             ((σ : ℂ) + (p.2 : ℂ) * Complex.I))))))‖
        = diagCoeff N n *
            (‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
             ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
             (‖(N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
                ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ *
              ‖(n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
                ((σ : ℂ) + (p.2 : ℂ) * Complex.I))))‖)) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff0,
            mul_assoc]
      _ ≤ diagCoeff N n *
            ((C * ((1 + |p.1|) ^ 6)⁻¹) * (C * ((1 + |p.2|) ^ 6)⁻¹) *
             ((N : ℝ) ^ (2 * σ) * (n : ℝ) ^ (-(1 + 2 * σ)))) := by
          have d1' : ‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
              C * ((1 + |p.1|) ^ 6)⁻¹ := by
            rw [div_eq_mul_inv] at hdec1
            exact hdec1
          have d2' : ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤
              C * ((1 + |p.2|) ^ 6)⁻¹ := by
            rw [div_eq_mul_inv] at hdec2
            exact hdec2
          have hmm : ‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
              ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤
              (C * ((1 + |p.1|) ^ 6)⁻¹) * (C * ((1 + |p.2|) ^ 6)⁻¹) :=
            mul_le_mul d1' d2' (norm_nonneg _) (mul_nonneg hC hi1)
          have hstep : (‖mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
              ‖mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I)‖) *
              (‖(N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
                ((σ : ℂ) + (p.2 : ℂ) * Complex.I))‖ *
               ‖(n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
                ((σ : ℂ) + (p.2 : ℂ) * Complex.I))))‖) ≤
              ((C * ((1 + |p.1|) ^ 6)⁻¹) * (C * ((1 + |p.2|) ^ 6)⁻¹)) *
              ((N : ℝ) ^ (2 * σ) * (n : ℝ) ^ (-(1 + 2 * σ))) := by
            rw [hNpow, hnpow]
            exact mul_le_mul hmm le_rfl (mul_nonneg hNpow0 hnpow0)
              (mul_nonneg (mul_nonneg hC hi1) (mul_nonneg hC hi2))
          exact mul_le_mul_of_nonneg_left hstep hcoeff0
      _ = diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) * (C * C * (N : ℝ) ^ (2 * σ)) *
            (((1 + |p.1|) ^ 6)⁻¹ * ((1 + |p.2|) ^ 6)⁻¹) := by
          ring

/-- `∫⁻ (1+|t|)^{-6}` is finite on `ℝ`. -/
theorem lintegral_inv_pow_six_lt_top :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹ < ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_pow_six
    (Filter.Eventually.of_forall (fun t => by positivity))]
  exact ENNReal.ofReal_lt_top

/-- `∫⁻ ‖diagTerm n‖` is bounded by the coefficient times the vertical factors. -/
theorem lintegral_norm_diagTerm_le {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {σ C : ℝ}
    {hC : 0 ≤ C}
    (hdec : ∀ t : ℝ, ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6)
    (n : ℕ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖
      ≤ ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
          (C * C * (N : ℝ) ^ (2 * σ))) *
        ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
         (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹)) := by
  have hcontI : Continuous fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹ :=
    ENNReal.continuous_ofReal.comp
      (Continuous.inv₀ (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ 6)
        (fun t => by positivity))
  have hA : 0 ≤ diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
      (C * C * (N : ℝ) ^ (2 * σ)) :=
    mul_nonneg (mul_nonneg (diagCoeff_nonneg N n)
      (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have hpoint : ∀ p : ℝ × ℝ,
      ENNReal.ofReal ‖diagTerm N Φ σ n p‖ ≤
        ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ))) *
          (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹) := by
    intro p
    have hb := norm_diagTerm_le (hC := hC) hN hdec n p
    have hi1 : (0 : ℝ) ≤ ((1 + |p.1|) ^ 6)⁻¹ := by positivity
    have hi2 : (0 : ℝ) ≤ ((1 + |p.2|) ^ 6)⁻¹ := by positivity
    calc ENNReal.ofReal ‖diagTerm N Φ σ n p‖
        ≤ ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ)) *
            (((1 + |p.1|) ^ 6)⁻¹ * ((1 + |p.2|) ^ 6)⁻¹)) :=
          ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ))) *
          (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹) := by
          rw [← ENNReal.ofReal_mul hi1, ← ENNReal.ofReal_mul hA]
  have hconst : ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
          (C * C * (N : ℝ) ^ (2 * σ))) *
        (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹))
      = ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
          (C * C * (N : ℝ) ^ (2 * σ))) *
        ∫⁻ p : ℝ × ℝ,
          (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹) :=
    lintegral_const_mul _ (by fun_prop)
  have hprod : ∫⁻ p : ℝ × ℝ,
        (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹)
      = (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
        (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) :=
    lintegral_prod_mul hcontI.aemeasurable hcontI.aemeasurable
  calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖
      ≤ ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ))) *
          (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹)) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ))) *
          ∫⁻ p : ℝ × ℝ,
            (ENNReal.ofReal ((1 + |p.1|) ^ 6)⁻¹ * ENNReal.ofReal ((1 + |p.2|) ^ 6)⁻¹) :=
        hconst
    _ = ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ))) *
          ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
           (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹)) :=
        by rw [hprod]

/-- Summability of the `∫⁻`-norms of the expanded terms. -/
theorem tsum_lintegral_norm_diagTerm_ne_top {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ}
    {σ C : ℝ} {hC : 0 ≤ C}
    (hdec : ∀ t : ℝ, ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6)
    (hσ : 0 < σ) :
    ∑' n : ℕ, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖ ≠ ∞ := by
  have hI := lintegral_inv_pow_six_lt_top
  have hK : ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) < ∞ := ENNReal.ofReal_lt_top
  have hsumm : Summable (fun n : ℕ => diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) :=
    summable_DNmajorant (N := N) (σ := 2 * σ) (by linarith)
  have hterm : ∀ n : ℕ,
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖
        ≤ ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) *
          (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
           ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
            (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := by
    intro n
    have h := lintegral_norm_diagTerm_le (hC := hC) hN hdec n
    have hA : 0 ≤ diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
        (C * C * (N : ℝ) ^ (2 * σ)) :=
      mul_nonneg (mul_nonneg (diagCoeff_nonneg N n)
        (Real.rpow_nonneg (by positivity) _)) (by positivity)
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖
        ≤ ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)) *
            (C * C * (N : ℝ) ^ (2 * σ))) *
          ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
           (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹)) := h
      _ = ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) *
          (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
           ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
            (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (diagCoeff_nonneg N n)
            (Real.rpow_nonneg (by positivity) _))]
          rw [mul_assoc]
  have hle : (∑' n : ℕ, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖)
      ≤ ENNReal.ofReal (DNmajorant N (2 * σ)) *
          (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
           ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
            (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := by
    calc ∑' n : ℕ, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖diagTerm N Φ σ n p‖
        ≤ ∑' n : ℕ, ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) *
            (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
             ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
              (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := ENNReal.tsum_le_tsum hterm
      _ = (∑' n : ℕ, ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ)))) *
            (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
             ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
              (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := by
          rw [show (∑' n : ℕ, ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) *
                (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
                 ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
                  (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))))
              = ∑' n : ℕ, (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
                 ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
                  (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) *
                ENNReal.ofReal (diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) from
              tsum_congr (fun n => mul_comm _ _)]
          rw [ENNReal.tsum_mul_left]
          rw [mul_comm]
      _ = ENNReal.ofReal (∑' n : ℕ, diagCoeff N n * (n : ℝ) ^ (-(1 + 2 * σ))) *
            (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
             ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
              (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (diagCoeff_nonneg N n)
              (Real.rpow_nonneg (by positivity) _)) hsumm]
      _ = ENNReal.ofReal (DNmajorant N (2 * σ)) *
            (ENNReal.ofReal (C * C * (N : ℝ) ^ (2 * σ)) *
             ((∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹) *
              (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 6)⁻¹))) := rfl
  refine ne_of_lt (lt_of_le_of_lt hle ?_)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hK (ENNReal.mul_lt_top hI hI))

/-- **Termwise integration of the (7.5) integrand** (`integral_tsum`). -/
theorem integral_diagIntegrand_eq_tsum {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {r σ : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) :
    ∫ p : ℝ × ℝ, diagIntegrand N Φ σ p =
      ∑' n : ℕ, ∫ p : ℝ × ℝ, diagTerm N Φ σ n p := by
  obtain ⟨M₆, hPS⟩ := PhiSix_of_ContDiff hr hr2 hΦ hsupp
  obtain ⟨C, hC⟩ := norm_mellin_decay_six (Φ := Φ) (M₆ := M₆) (a := σ) (b := σ)
    hσ hPS.hder (fun n hn => hPS.hcont (n + 1) (by omega))
    (fun n hn x hx => hPS.hsupp n (by omega) x hx) hPS.hM
  have hdec : ∀ t : ℝ, ‖mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 6 :=
    fun t => hC σ ⟨le_rfl, le_rfl⟩ t
  have hC0 : 0 ≤ C := by
    have h := hdec 0
    have h2 : (0 : ℝ) ≤ C / (1 + |(0 : ℝ)|) ^ 6 := le_trans (norm_nonneg _) h
    simpa using h2
  have hsupp0 : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    hPS.hsupp 0 (by norm_num)
  have hcont0 : Continuous Φ := hPS.hcont 0 (by norm_num)
  obtain ⟨MΦ, hMΦ⟩ := exists_bound_of_continuous_of_support_subset (a := 1 / 3) (b := 2 / 3)
    hcont0 hsupp0
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (diagTerm N Φ σ n) volume := fun n =>
    (continuous_diagTerm hN hσ hcont0 hsupp0 hMΦ n).aestronglyMeasurable
  have hfin := tsum_lintegral_norm_diagTerm_ne_top (hC := hC0) hN hdec hσ
  have hfin' : ∑' (n : ℕ), ∫⁻ (a : ℝ × ℝ), ‖diagTerm N Φ σ n a‖ₑ ≠ ∞ := by
    have hEq : (∑' (n : ℕ), ∫⁻ (p : ℝ × ℝ), ENNReal.ofReal ‖diagTerm N Φ σ n p‖) =
        (∑' (n : ℕ), ∫⁻ (a : ℝ × ℝ), ‖diagTerm N Φ σ n a‖ₑ) := by
      congr 1
      funext n
      exact lintegral_congr (fun a => ofReal_norm (diagTerm N Φ σ n a))
    rwa [hEq] at hfin
  have h := integral_tsum hmeas hfin'
  rw [show (fun p : ℝ × ℝ => diagIntegrand N Φ σ p)
      = fun p : ℝ × ℝ => ∑' n : ℕ, diagTerm N Φ σ n p from funext (diagIntegrand_eq_tsum)]
  exact h

theorem cpow_ratio_eq (n N : ℕ) (hN : 0 < N) (hn : 0 < n) (w : ℂ) :
    (N : ℂ) ^ w * (n : ℂ) ^ (-w) = (((n : ℝ) / N : ℝ) : ℂ) ^ (-w) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (N : ℂ) = ((N : ℝ) : ℂ) from by push_cast; ring,
      show (n : ℂ) = ((n : ℝ) : ℂ) from by push_cast; ring, Complex.cpow_neg]
  rw [show ((N : ℝ) : ℂ) ^ w * (((n : ℝ) : ℂ) ^ w)⁻¹
      = ((N : ℝ) : ℂ) ^ w / ((n : ℝ) : ℂ) ^ w from (div_eq_mul_inv ..).symm]
  rw [← Complex.div_cpow_ofReal_nonneg hNpos.le hnpos.le w]
  have hratio : (((N : ℝ) : ℂ) / ((n : ℝ) : ℂ)) = (((n : ℝ) / N : ℝ) : ℂ)⁻¹ := by
    push_cast
    field_simp
  rw [hratio, Complex.inv_cpow]
  · rw [Complex.cpow_neg]
  · rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact fun h => by linarith [Real.pi_pos, h]

theorem integral_diagTerm {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {r σ : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) (n : ℕ) :
    ∫ p : ℝ × ℝ, diagTerm N Φ σ n p =
      (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * ((2 * (Real.pi : ℂ)) * Φ ((n : ℝ) / N)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : diagCoeff N 0 = 0 := by
      unfold diagCoeff
      have h0 : (vonMangoldt 0 : ℝ) = 0 := by simp
      simp [h0]
    rw [diagTerm_zero, hz]
    simp
  · have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hN.ne')
    have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let g : ℝ → ℂ := fun t =>
      (((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
    have hIntg : (∫ t : ℝ, g t) = (2 * (Real.pi : ℂ)) * Φ ((n : ℝ) / N) := by
      have h := Phi_eq_contour_of_ContDiff (Φ := Φ) (r := r) (σ := σ) hr hr2 hΦ hsupp hσ
        (u := (n : ℝ) / N) (by positivity)
      have h1 : (∫ t : ℝ, ((((n : ℝ) / N : ℝ) : ℂ)) ^
            (-((σ : ℂ) + Complex.I * (t : ℂ))) *
          mellin Φ ((σ : ℂ) + Complex.I * (t : ℂ))) = ∫ t : ℝ, g t := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
        unfold g
        dsimp only
        rw [mul_comm Complex.I (t : ℂ)]
      rw [← h1, h]
      field_simp
    have key : ∀ p : ℝ × ℝ,
        (N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((σ : ℂ) + (p.2 : ℂ) * Complex.I)))) =
        (n : ℂ)⁻¹ *
          (((((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * Complex.I))) *
           ((((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * Complex.I)))) := by
      intro p
      have h1 := cpow_ratio_eq n N hN hn ((σ : ℂ) + (p.1 : ℂ) * Complex.I)
      have h2 := cpow_ratio_eq n N hN hn ((σ : ℂ) + (p.2 : ℂ) * Complex.I)
      have hsplit : (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((σ : ℂ) + (p.2 : ℂ) * Complex.I))) : ℂ) =
          (-1) + (-((σ : ℂ) + (p.1 : ℂ) * Complex.I)) +
            (-((σ : ℂ) + (p.2 : ℂ) * Complex.I)) := by ring
      rw [Complex.cpow_add (x := (N : ℂ)) _ _ hNne, hsplit]
      rw [Complex.cpow_add (x := (n : ℂ)) _ _ hnne]
      rw [Complex.cpow_add (x := (n : ℂ)) _ _ hnne]
      rw [Complex.cpow_neg_one]
      conv_rhs => rw [← h1, ← h2]
      ring
    have hterm : ∀ p : ℝ × ℝ, diagTerm N Φ σ n p =
        (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (g p.1 * g p.2) := by
      intro p
      rw [diagTerm_eq_coeff]
      have hk := key p
      calc (diagCoeff N n : ℂ) * (mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
            mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
            ((N : ℂ) ^ (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
              ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) *
             (n : ℂ) ^ (-(1 + (((σ : ℂ) + (p.1 : ℂ) * Complex.I) +
               ((σ : ℂ) + (p.2 : ℂ) * Complex.I))))))
          = (diagCoeff N n : ℂ) * (mellin Φ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
            mellin Φ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) *
            ((n : ℂ)⁻¹ *
              ((((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * Complex.I)) *
               (((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * Complex.I))))) := by
              rw [hk]
        _ = (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (g p.1 * g p.2) := by
              unfold g
              ring
    have hprod : (∫ p : ℝ × ℝ, g p.1 * g p.2) =
        (∫ t : ℝ, g t) * ∫ t : ℝ, g t := by
      change (∫ p : ℝ × ℝ, g p.1 * g p.2 ∂((volume : Measure ℝ).prod volume)) =
        (∫ t : ℝ, g t) * ∫ t : ℝ, g t
      exact integral_prod_mul g g
    calc ∫ p : ℝ × ℝ, diagTerm N Φ σ n p
        = ∫ p : ℝ × ℝ, (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (g p.1 * g p.2) := by
            simp_rw [hterm]
      _ = (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (∫ p : ℝ × ℝ, g p.1 * g p.2) := by
            exact integral_const_mul _ _
      _ = (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * ((∫ t : ℝ, g t) * ∫ t : ℝ, g t) := by
            rw [hprod]
      _ = (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ *
            ((2 * (Real.pi : ℂ)) * Φ ((n : ℝ) / N)) ^ 2 := by
            rw [hIntg]
            ring

noncomputable def Ddiag (N : ℕ) (Φ : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (Φ ((n : ℝ) / N)) ^ 2

theorem seven5_double_contour_eq {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {r σ : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) (_hσ9 : σ ≤ 1 / 9) :
    doubleContourDN N Φ σ = Ddiag N Φ := by
  rw [doubleContourDN, integral_diagIntegrand_eq_tsum hN hr hr2 hΦ hsupp hσ]
  rw [show (∑' n : ℕ, ∫ p : ℝ × ℝ, diagTerm N Φ σ n p) =
      ∑' n : ℕ, (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ *
        ((2 * (Real.pi : ℂ)) * Φ ((n : ℝ) / N)) ^ 2 from
      tsum_congr (fun n => integral_diagTerm hN hr hr2 hΦ hsupp hσ n)]
  rw [show (1 / (2 * (Real.pi : ℂ))) ^ 2 *
      (∑' n : ℕ, (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ *
        ((2 * (Real.pi : ℂ)) * Φ ((n : ℝ) / N)) ^ 2) =
      ∑' n : ℕ, (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (Φ ((n : ℝ) / N)) ^ 2 from by
    rw [← tsum_mul_left]
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    refine tsum_congr (fun n => ?_)
    field_simp]
  rfl

end BandCollapse